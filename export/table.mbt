// The expression table: the expression with each id of the export.
//
// By default every expression is built (interned) as soon as its line is
// read, and kept. With `drop_proofs`, compound expressions (applications,
// binders, lets, projections) are only recorded, compactly, as their kind and
// the ids of their parts. A declaration's terms are built when its line is
// read, in a scratch generation of the intern table (see
// `@kernel.begin_scratch`) that ends once the declaration has been added:
// the terms the environment keeps (types, definitions) become permanent and
// are kept here by id; the others (theorem values, which `Env` drops) are
// freed, and only their records stay, should a later line refer to them.

///|
const ChunkBits = 20

///|
const ChunkMask = 1048575 // (1 << ChunkBits) - 1

///|
/// A growable array in fixed-size chunks: it can hold more than 2^31 bytes,
/// and growing it never copies its elements.
priv struct Chunked[T] {
  chunks : Array[FixedArray[T]]
  mut len : Int32
  default : T
}

///|
fn[T] Chunked::new(default : T) -> Chunked[T] {
  { chunks: [], len: 0, default, }
}

///|
fn[T] Chunked::get(self : Chunked[T], i : Int32) -> T {
  self.chunks[i >> ChunkBits][i & ChunkMask]
}

///|
fn[T] Chunked::set(self : Chunked[T], i : Int32, v : T) -> Unit {
  while self.len <= i {
    self.push(self.default)
  }
  self.chunks[i >> ChunkBits][i & ChunkMask] = v
}

///|
fn[T] Chunked::push(self : Chunked[T], v : T) -> Unit {
  if self.len >> ChunkBits >= self.chunks.length() {
    self.chunks.push(FixedArray::make(1 << ChunkBits, self.default))
  }
  self.chunks[self.len >> ChunkBits][self.len & ChunkMask] = v
  self.len += 1
}

///|
/// Keeps the first n elements (n <= len).
fn[T] Chunked::truncate(self : Chunked[T], n : Int32) -> Unit {
  self.len = n
  let keep = (n + ChunkMask) >> ChunkBits
  while self.chunks.length() > keep {
    self.chunks.pop() |> ignore
  }
}

// Record kinds (the low 4 bits of a record's first word). A record is one or
// two units of three words; a unit's other two words hold expression ids.

///|
const KApp = 0 // fn, arg

///|
const KLam = 1 // binder info and name above the kind; type, body

///|
const KPi = 2

///|
const KLamWide = 3 // binder info above the kind; type, body; then name

///|
const KPiWide = 4

///|
const KLet = 5 // type, value; then name, body

///|
const KProj = 6 // index above the kind; type name, struct

///|
const KAlias = 7 // the same expression as another id (mdata)

///|
/// Names below this fit in the first word of a binder's record.
const NarrowNames = 33554432 // 1 << 25

///|
/// Marks an id that has not been defined.
const Undefined = -2147483648

///|
priv struct ExprTable {
  drop_proofs : Bool
  // Per id: Undefined, -(i + 1) for live[i], or the first unit of its record.
  slots : Chunked[Int32]
  live : Chunked[@kernel.Expr?]
  w0 : Chunked[Int32]
  w1 : Chunked[Int32]
  w2 : Chunked[Int32]
  // Records read since the last declaration: their ids and first unit.
  pending : Array[Int32]
  mut pending_start : Int32
  // The terms built since the last declaration: those of pending records by
  // unit (minus pending_start), others by id.
  recent : Array[@kernel.Expr?]
  built : @hashmap.HashMap[Int32, @kernel.Expr]
}

///|
fn ExprTable::new(drop_proofs : Bool) -> ExprTable {
  {
    drop_proofs,
    slots: Chunked::new(Undefined),
    live: Chunked::new(None),
    w0: Chunked::new(0),
    w1: Chunked::new(0),
    w2: Chunked::new(0),
    pending: [],
    pending_start: 0,
    recent: [],
    built: @hashmap.HashMap([]),
  }
}

///|
fn ExprTable::defined(self : ExprTable, id : Int32) -> Bool {
  id >= 0 && id < self.slots.len && self.slots.get(id) != Undefined
}

///|
/// Defines id as e.
fn ExprTable::set_live(self : ExprTable, id : Int32, e : @kernel.Expr) -> Unit {
  self.live.push(Some(e))
  self.slots.set(id, -self.live.len)
}

///|
fn ExprTable::unit(self : ExprTable, a : Int32, b : Int32, c : Int32) -> Unit {
  self.w0.push(a)
  self.w1.push(b)
  self.w2.push(c)
  if self.drop_proofs {
    self.recent.push(None)
  }
}

///|
/// Defines id by a record (when dropping proofs) or as the expression built
/// by mk from the expressions of the record's ids.
fn ExprTable::record(
  self : ExprTable,
  id : Int32,
  w0 : Int32,
  w1 : Int32,
  w2 : Int32,
  extra? : (Int32, Int32),
  names~ : Array[String?],
) -> Unit {
  if !self.drop_proofs {
    self.set_live(id, self.build(w0, w1, w2, extra, names))
    return
  }
  let first = self.w0.len
  self.unit(w0, w1, w2)
  if extra is Some((a, b)) {
    self.unit(a, b, 0)
  }
  self.slots.set(id, first)
  self.pending.push(id)
}

///|
fn ExprTable::app(self : ExprTable, id : Int32, f : Int32, a : Int32) -> Unit {
  self.record(id, KApp, f, a, names=[])
}

///|
fn ExprTable::binder(
  self : ExprTable,
  id : Int32,
  lam : Bool,
  name : Int32,
  ty : Int32,
  body : Int32,
  bi : @kernel.BinderInfo,
  names : Array[String?],
) -> Unit {
  let bi = match bi {
    Default => 0
    Implicit => 1
    StrictImplicit => 2
    InstImplicit => 3
  }
  if name < NarrowNames {
    let k = if lam { KLam } else { KPi }
    self.record(id, k | (bi << 4) | (name << 6), ty, body, names~)
  } else {
    let k = if lam { KLamWide } else { KPiWide }
    self.record(id, k | (bi << 4), ty, body, extra=(name, 0), names~)
  }
}

///|
fn ExprTable::let_in(
  self : ExprTable,
  id : Int32,
  name : Int32,
  ty : Int32,
  val : Int32,
  body : Int32,
  names : Array[String?],
) -> Unit {
  self.record(id, KLet, ty, val, extra=(name, body), names~)
}

///|
fn ExprTable::proj(
  self : ExprTable,
  id : Int32,
  name : Int32,
  idx : Int32,
  s : Int32,
  names : Array[String?],
) -> Unit {
  self.record(id, KProj | (idx << 4), name, s, names~)
}

///|
fn ExprTable::same_as(self : ExprTable, id : Int32, target : Int32) -> Unit {
  if self.drop_proofs {
    self.record(id, KAlias, target, 0, names=[])
  } else {
    self.slots.set(id, self.slots.get(target))
  }
}

///|
/// The expression with this id, if it is live or built already.
fn ExprTable::ready(self : ExprTable, id : Int32) -> @kernel.Expr? {
  let s = self.slots.get(id)
  if s < 0 {
    self.live.get(-s - 1)
  } else if s >= self.pending_start {
    self.recent[s - self.pending_start]
  } else {
    self.built.get(id)
  }
}

///|
fn ExprTable::set_built(self : ExprTable, id : Int32, e : @kernel.Expr) -> Unit {
  let s = self.slots.get(id)
  if s >= self.pending_start {
    self.recent[s - self.pending_start] = Some(e)
  } else {
    self.built[id] = e
  }
}

///|
/// Builds the expression of a record whose parts are ready.
fn ExprTable::build(
  self : ExprTable,
  w0 : Int32,
  w1 : Int32,
  w2 : Int32,
  extra : (Int32, Int32)?,
  names : Array[String?],
) -> @kernel.Expr {
  let get = id => self.ready(id).unwrap()
  let bi = fn() -> @kernel.BinderInfo {
    match (w0 >> 4) & 3 {
      1 => Implicit
      2 => StrictImplicit
      3 => InstImplicit
      _ => Default
    }
  }
  let name = (i : Int32) => names[i].unwrap()
  match w0 & 15 {
    KApp => @kernel.app(get(w1), get(w2))
    KLam => @kernel.lam(name(w0 >> 6), get(w1), get(w2), bi())
    KPi => @kernel.pi(name(w0 >> 6), get(w1), get(w2), bi())
    KLamWide => @kernel.lam(name(extra.unwrap().0), get(w1), get(w2), bi())
    KPiWide => @kernel.pi(name(extra.unwrap().0), get(w1), get(w2), bi())
    KLet => {
      let (n, body) = extra.unwrap()
      @kernel.let_in(name(n), get(w1), get(w2), get(body))
    }
    KProj => @kernel.proj(name(w1), w0 >> 4, get(w2))
    KAlias => get(w1)
    _ => abort("bad expression record")
  }
}

///|
/// Pushes the ids the record at u refers to that are not ready; returns
/// whether there were any.
fn ExprTable::push_todo(
  self : ExprTable,
  u : Int32,
  stack : Array[Int32],
) -> Bool {
  let n = stack.length()
  let push = p => if self.ready(p) is None { stack.push(p) }
  match self.w0.get(u) & 15 {
    KLet => {
      push(self.w1.get(u))
      push(self.w2.get(u))
      push(self.w1.get(u + 1))
    }
    KProj => push(self.w2.get(u))
    KAlias => push(self.w1.get(u))
    _ => {
      push(self.w1.get(u))
      push(self.w2.get(u))
    }
  }
  stack.length() > n
}

///|
/// The number of units of the record at u.
fn ExprTable::units(self : ExprTable, u : Int32) -> Int32 {
  match self.w0.get(u) & 15 {
    KLamWide | KPiWide | KLet => 2
    _ => 1
  }
}

///|
/// The expression with a defined id, building it (and its parts) if needed.
fn ExprTable::get(
  self : ExprTable,
  id : Int32,
  names : Array[String?],
) -> @kernel.Expr {
  if self.ready(id) is Some(e) {
    return e
  }
  // Iteratively, since terms can be deep.
  let stack = [id]
  while stack.last() is Some(id) {
    if self.ready(id) is Some(_) {
      stack.pop() |> ignore
      continue
    }
    let u = self.slots.get(id)
    if !self.push_todo(u, stack) {
      stack.pop() |> ignore
      let extra = if self.units(u) == 2 {
        Some((self.w0.get(u + 1), self.w1.get(u + 1)))
      } else {
        None
      }
      let e = self.build(
        self.w0.get(u),
        self.w1.get(u),
        self.w2.get(u),
        extra,
        names,
      )
      self.set_built(id, e)
    }
  }
  self.ready(id).unwrap()
}

///|
/// Called once a declaration whose terms were built in a scratch generation
/// has been added and the generation has ended: the terms that became
/// permanent are kept by id, and the records of those read since the last
/// declaration are freed.
fn ExprTable::settle(self : ExprTable) -> Unit {
  for id, e in self.built {
    if self.slots.get(id) >= 0 && @kernel.is_permanent(e) {
      self.set_live(id, e)
    }
  }
  self.built.clear()
  for id in self.pending {
    let u = self.slots.get(id)
    if u >= self.pending_start &&
      self.recent[u - self.pending_start] is Some(e) &&
      @kernel.is_permanent(e) {
      self.set_live(id, e)
    }
  }
  self.recent.clear()
  let mut w = self.pending_start
  for id in self.pending {
    let u = self.slots.get(id)
    if u < w {
      continue // live, or moved already (an id defined twice)
    }
    let n = self.units(u)
    for k in 0..<n {
      self.w0.set(w + k, self.w0.get(u + k))
      self.w1.set(w + k, self.w1.get(u + k))
      self.w2.set(w + k, self.w2.get(u + k))
    }
    self.slots.set(id, w)
    w += n
  }
  self.w0.truncate(w)
  self.w1.truncate(w)
  self.w2.truncate(w)
  self.pending.clear()
  self.pending_start = w
}
