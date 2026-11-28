import { lessons } from './lessons.js';
import { prelude } from './prelude.js';

const $ = (sel, el = document) => el.querySelector(sel);
const h = (tag, attrs = {}, ...kids) => {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === 'html') el.innerHTML = v;
    else if (k.startsWith('on')) el.addEventListener(k.slice(2), v);
    else if (v !== undefined && v !== false) el.setAttribute(k, v);
  }
  for (const kid of kids.flat()) if (kid != null) el.append(kid);
  return el;
};
const esc = s => s.replace(/[&<>]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' })[c]);

// ---------------------------------------------------------------- progress

const store = JSON.parse(localStorage.getItem('moonlean-tutorial') || '{}');
store.done ??= {};
store.code ??= {};
const save = () => localStorage.setItem('moonlean-tutorial', JSON.stringify(store));

// ---------------------------------------------------------------- kernel

let pg = null;
let surface = [];
const status = $('#status');

let backend = 'js';

// MoonLean compiled to wasm-gc. Strings cross the boundary as JS strings via the
// js-string builtins, so this needs a browser that supports them (Chrome 130+,
// Firefox 134+); otherwise fall back to the JS build.
async function loadWasm() {
  const opts = { builtins: ['js-string'], importedStringConstants: '_' };
  if (!WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0]), opts)) throw new Error('no wasm');
  const res = await fetch('./playground.wasm');
  if (!res.ok) throw new Error('playground.wasm missing');
  const { instance } = await WebAssembly.instantiate(await res.arrayBuffer(), { spectest: { print_char() {} } }, opts);
  return instance.exports;
}

async function boot() {
  const want = new URLSearchParams(location.search).get('backend');
  try {
    if (want === 'js') throw new Error('js requested');
    pg = await loadWasm();
    backend = 'wasm-gc';
  } catch (e) {
    if (want === 'wasm') console.warn('wasm-gc backend unavailable:', e);
    try {
      pg = await import('./playground.js');
    } catch (e2) {
      status.textContent = 'playground missing: run tutorial/serve.sh';
      status.className = 'status err';
      throw e2;
    }
  }
  pg.reset(360);
  const t0 = performance.now();
  let total = 0;
  for (const f of prelude) {
    status.textContent = `checking prelude: ${f}.ndjson…`;
    const text = await (await fetch(`../../tests/lean/${f}.ndjson`)).text();
    const r = JSON.parse(pg.load_export(text));
    total += r.checked;
    if (r.errors?.length) console.warn(f, r.errors);
  }
  status.title = backend === 'wasm-gc' ? 'MoonLean compiled to WebAssembly (wasm-gc)' : 'MoonLean compiled to JavaScript';
  status.textContent = `kernel ready (MoonLean · ${backend}) · ${total} prelude declarations checked in ${Math.round(performance.now() - t0)} ms`;
  status.className = 'status ok';
  document.querySelectorAll('.run').forEach(b => (b.disabled = false));
}

// Runs src in the environment called envName: 'main' (the prelude) or 'rh'
// (the statement of the Riemann hypothesis, see loadRH).
function run(src, envName = 'main') {
  if (!pg) return [{ status: 'error', line: 1, head: '', out: 'the kernel is still loading' }];
  if (envName === 'rh' && !rh.loaded) return [{ status: 'error', line: 1, head: '', out: 'load the statement of the Riemann hypothesis first (the button above)' }];
  try {
    pg.select(envName);
    return JSON.parse(pg.run(src));
  } catch (e) {
    return [{ status: 'error', line: 1, head: '', out: `internal error: ${e.message}` }];
  } finally {
    pg.select('main');
  }
}

// The statement of the Riemann hypothesis and everything it mentions, cut out
// of the Comparator challenge export by tutorial/rh/build.sh, with the proofs
// of theorems left out. It is streamed into its own environment and checked.
const rh = { loaded: false, info: null };
async function loadRH(progress) {
  const res = await fetch('./rh.ndjson.gz');
  if (!res.ok) throw new Error('rh.ndjson.gz is missing: run tutorial/rh/build.sh');
  const total = Number(res.headers.get('content-length')) || 0;
  let got = 0;
  let gzip = null;
  let counted = res.body.pipeThrough(new TransformStream({
    transform(chunk, ctl) { got += chunk.length; gzip ??= chunk[0] === 0x1f && chunk[1] === 0x8b; ctl.enqueue(chunk); },
  }));
  // a server may already have decoded it (Content-Encoding: gzip)
  const [probe, body] = counted.tee();
  const first = await probe.getReader().read();
  if (!first.done && first.value[0] === 0x1f && first.value[1] === 0x8b) counted = body.pipeThrough(new DecompressionStream('gzip'));
  else counted = body;
  const reader = counted.pipeThrough(new TextDecoderStream()).getReader();
  const t0 = performance.now();
  let started = false, head = '', meta = null;
  pg.select('rh');
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) break;
      let chunk = value;
      if (!started) {
        // the meta line lists the theorems whose proofs were left out
        head += chunk;
        const nl = head.indexOf('\n');
        if (nl < 0) continue;
        meta = JSON.parse(head.slice(0, nl)).meta;
        pg.stream_begin((meta.moonlean?.trusted ?? []).join('\n'));
        started = true;
        chunk = head;
      }
      const err = pg.stream_feed(chunk);
      if (err) throw new Error(err);
      progress(got, total);
      await new Promise(r => setTimeout(r));
    }
    const r = JSON.parse(pg.stream_end());
    if (r.error) throw new Error(r.error);
    if (r.errors.length) throw new Error(r.errors[0]);
    rh.loaded = true;
    rh.info = { ...r, unproved: meta.moonlean?.trusted?.length ?? 0, bytes: got, ms: Math.round(performance.now() - t0) };
    return rh.info;
  } finally {
    pg.select('main');
  }
}

function rhPanel() {
  const out = h('div', { class: 'rh-status' });
  const bar = h('progress', { max: 1, value: 0, hidden: true });
  const done = i => {
    btn.disabled = true;
    btn.textContent = '✓ loaded';
    bar.hidden = true;
    out.textContent = `${i.added.toLocaleString()} declarations checked in ${(i.ms / 1000).toFixed(1)} s ` +
      `(${(i.bytes / 1e6).toFixed(1)} MB gzipped), ${i.unproved.toLocaleString()} of them theorems given without their proofs.`;
  };
  const btn = h('button', { class: 'primary run', disabled: !pg, onclick: async () => {
    btn.disabled = true;
    bar.hidden = false;
    btn.textContent = 'loading…';
    try {
      done(await loadRH((got, total) => { if (total) bar.value = got / total; out.textContent = `${(got / 1e6).toFixed(1)} MB`; }));
    } catch (e) {
      btn.disabled = false;
      btn.textContent = 'Load the statement';
      bar.hidden = true;
      out.textContent = `✗ ${e.message}`;
    }
  } }, 'Load the statement');
  if (rh.loaded) done(rh.info);
  return h('div', { class: 'rh-panel' }, btn, bar, out);
}

// ---------------------------------------------------------------- output

function renderTree(node) {
  const li = h('li', {});
  const label = h('span', { class: `tk tk-${node.k}` }, node.t);
  if (node.id !== undefined) label.dataset.binder = node.id;
  if (node.ref !== undefined) {
    label.dataset.ref = node.ref;
    label.title = `bound by ${node.name}`;
    label.textContent = `${node.t}  (${node.name})`;
  }
  li.append(label);
  if (node.c.length) li.append(h('ul', {}, node.c.map(renderTree)));
  return li;
}

function treeView(tree) {
  const root = h('ul', { class: 'tree' }, renderTree(tree));
  root.addEventListener('mouseover', e => {
    const ref = e.target.dataset?.ref;
    if (ref === undefined) return;
    root.querySelectorAll(`[data-binder="${ref}"], [data-ref="${ref}"]`).forEach(x => x.classList.add('hl'));
  });
  root.addEventListener('mouseout', () => root.querySelectorAll('.hl').forEach(x => x.classList.remove('hl')));
  return root;
}

function stepsView(steps) {
  return h('ol', { class: 'steps' }, steps.map((s, i) => {
    const m = s.rule.match(/^(\S+)/);
    const rule = i === 0 ? 'start' : m[1];
    return h('li', {},
      h('span', { class: `rule rule-${rule.replace(/[^a-zA-Z]/g, '') || 'x'}`, title: s.rule }, i === 0 ? 'start' : s.rule),
      h('code', {}, s.term));
  }));
}

function renderResults(out, results, { firstCheckLine = Infinity } = {}) {
  out.innerHTML = '';
  for (const r of results) {
    const isCheck = r.line >= firstCheckLine;
    const icon = r.status === 'ok' ? '✓' : r.status === 'info' ? '·' : '✗';
    const item = h('div', { class: `res res-${r.status}${isCheck ? ' res-check' : ''}` },
      h('div', { class: 'res-head' },
        h('span', { class: 'icon' }, icon),
        h('span', { class: 'line' }, isCheck ? 'check' : `line ${r.line}`),
        h('code', {}, r.head)),
      r.out && !r.tree ? h('pre', {}, r.out) : null,
      r.steps ? stepsView(r.steps) : null,
      r.tree ? h('div', {}, h('pre', {}, r.out), treeView(r.tree)) : null,
      r.decl?.text && r.status === 'ok' ? h('details', {}, h('summary', {}, 'declaration'), h('pre', {}, r.decl.text)) : null,
      r.decls ? h('details', {}, h('summary', {}, 'generated declarations'), h('pre', {}, r.decls.map(d => d.text).join('\n\n'))) : null);
    if (/unexpected character '\?'/.test(r.out)) item.append(h('div', { class: 'hint' }, 'Replace each ? with your answer.'));
    out.append(item);
  }
  if (!results.length) out.append(h('div', { class: 'res res-info' }, 'nothing to run'));
}

// ---------------------------------------------------------------- editor

const SYMBOLS = ['→', '≡', 'λ', '∀', '≤', '⦃⦄'];

function editor(key, initial, { rows, onRun, runLabel = 'Run', extraButtons = [] } = {}) {
  const ta = h('textarea', { class: 'code', spellcheck: 'false' });
  ta.value = store.code[key] ?? initial;
  const fit = () => { ta.style.height = 'auto'; ta.style.height = Math.max(ta.scrollHeight, 40) + 'px'; };
  ta.rows = rows ?? Math.max(2, ta.value.split('\n').length);
  ta.addEventListener('input', () => {
    // ASCII shorthands for the symbols.
    const pos = ta.selectionStart;
    const before = ta.value.slice(0, pos);
    const m = before.match(/\\(to|equiv|fun|forall|le|lam)$/);
    if (m) {
      const sym = { to: '→', equiv: '≡', fun: 'λ', lam: 'λ', forall: '∀', le: '≤' }[m[1]];
      ta.value = before.slice(0, -m[0].length) + sym + ta.value.slice(pos);
      ta.selectionStart = ta.selectionEnd = pos - m[0].length + sym.length;
    }
    if (ta.value === initial) delete store.code[key]; else store.code[key] = ta.value;
    save();
    fit();
  });
  ta.addEventListener('keydown', e => {
    if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); onRun(); }
    if (e.key === 'Tab') {
      e.preventDefault();
      const p = ta.selectionStart;
      ta.setRangeText('  ', p, ta.selectionEnd, 'end');
    }
  });
  const insert = s => () => { ta.setRangeText(s, ta.selectionStart, ta.selectionEnd, 'end'); ta.focus(); ta.dispatchEvent(new Event('input')); };
  const bar = h('div', { class: 'bar' },
    h('button', { class: 'run primary', onclick: onRun, disabled: !pg }, runLabel),
    ...extraButtons,
    h('button', { class: 'ghost', title: 'restore the original code', onclick: () => { ta.value = initial; ta.dispatchEvent(new Event('input')); } }, 'Reset'),
    h('span', { class: 'syms' }, SYMBOLS.map(s => h('button', { class: 'sym', title: `insert ${s}`, onclick: insert(s) }, s))));
  requestAnimationFrame(fit);
  return { ta, bar };
}

function playground(key, code, caption, envName) {
  const out = h('div', { class: 'out' });
  const ed = editor(key, code, { onRun: () => renderResults(out, run(ed.ta.value, envName)) });
  return h('div', { class: 'play' }, ed.ta, ed.bar, caption ? h('p', { class: 'caption', html: caption }) : null, out);
}

function exercise(key, ex, onPass, envName) {
  const out = h('div', { class: 'out' });
  const badge = h('span', { class: 'badge' }, store.done[key] ? '✓ solved' : 'exercise');
  const box = h('div', { class: `exercise${store.done[key] ? ' solved' : ''}` });
  const check = () => {
    const src = ed.ta.value;
    const firstCheckLine = src.split('\n').length + 1;
    const results = run(src + '\n' + ex.check, envName);
    renderResults(out, results, { firstCheckLine });
    const ok = !/\?/.test(src.replace(/--.*$/gm, '')) && results.length > 0 && results.every(r => r.status === 'ok');
    out.prepend(h('div', { class: `verdict ${ok ? 'pass' : 'fail'}` }, ok ? '✓ Correct, the kernel accepts everything.' : '✗ Not yet: see the messages below.'));
    if (ok) {
      store.done[key] = true; save();
      box.classList.add('solved'); badge.textContent = '✓ solved';
      onPass();
    }
  };
  const hintEl = ex.hint ? h('div', { class: 'hint', html: ex.hint, hidden: true }) : null;
  const ed = editor(key, ex.starter, {
    onRun: check, runLabel: 'Check',
    extraButtons: [
      ex.hint ? h('button', { class: 'ghost', onclick: () => (hintEl.hidden = !hintEl.hidden) }, 'Hint') : null,
      h('button', { class: 'ghost', onclick: () => { if (confirm('Show the solution?')) { ed.ta.value = ex.solution; ed.ta.dispatchEvent(new Event('input')); } } }, 'Solution'),
    ].filter(Boolean),
  });
  box.append(
    h('div', { class: 'ex-title' }, badge, h('strong', {}, ex.title)),
    h('p', { html: ex.prompt }), ed.ta, ed.bar, hintEl,
    ex.check ? h('details', { class: 'checks' }, h('summary', {}, 'what is checked'), h('pre', {}, ex.check)) : null,
    out);
  return box;
}

function quiz(key, q, onPass) {
  const box = h('div', { class: 'quiz' });
  const expl = h('div', { class: 'explain', html: q.explain, hidden: true });
  const opts = q.options.map((o, i) => h('button', {
    class: 'opt', html: o,
    onclick: () => {
      opts.forEach((b, j) => { b.classList.toggle('right', j === q.answer); b.classList.toggle('wrong', j === i && i !== q.answer); });
      expl.hidden = false;
      if (i === q.answer) { store.done[key] = true; save(); onPass(); }
    },
  }));
  box.append(h('div', { class: 'ex-title' }, h('span', { class: 'badge' }, 'quiz'), h('span', { html: q.q })), h('div', { class: 'opts' }, opts), expl);
  if (store.done[key]) { opts[q.answer].classList.add('right'); expl.hidden = false; }
  return box;
}

function surfaceCard(s) {
  return h('div', { class: 'surface-card' },
    h('div', { class: 'sc-head' }, h('code', {}, s.name), ' ', h('span', {}, s.comment)),
    h('div', { class: 'sc-body' },
      h('div', {}, h('div', { class: 'sc-label' }, 'Lean source'), h('pre', { class: 'lean' }, s.source)),
      h('div', {}, h('div', { class: 'sc-label' }, 'elaborated (pp.all)'), h('pre', { class: 'kernel' }, s.outputs.map(o => o.text).join('\n\n')))));
}

async function ndjsonCard(spec) {
  const pre = h('pre', { class: 'ndjson' }, 'loading…');
  const card = h('div', { class: 'surface-card' },
    h('div', { class: 'sc-head' }, h('code', {}, `tests/lean/${spec.file}.ndjson`), ` lines ${spec.from}–${spec.to}`),
    h('div', { class: 'sc-body' },
      h('div', {}, h('div', { class: 'sc-label' }, 'Lean source'), h('pre', { class: 'lean' }, spec.lean)),
      h('div', {}, h('div', { class: 'sc-label' }, 'lean4export output'), pre)));
  fetch(`../../tests/lean/${spec.file}.ndjson`).then(r => r.text()).then(t => {
    pre.textContent = t.split('\n').slice(spec.from - 1, spec.to).join('\n');
  });
  return card;
}

// ---------------------------------------------------------------- lessons

const toc = $('#toc');
const lessonEl = $('#lesson');

function lessonProgress(l) {
  const keys = l.blocks.flatMap((b, i) => (b.ex || b.quiz ? [`${l.id}:${i}`] : []));
  return [keys.filter(k => store.done[k]).length, keys.length];
}

function renderToc() {
  toc.innerHTML = '';
  const cur = currentLesson();
  for (const l of lessons) {
    const [d, n] = lessonProgress(l);
    toc.append(h('a', { href: `#${l.id}`, class: l.id === cur.id ? 'cur' : '' },
      h('span', {}, l.title), h('span', { class: `prog${d === n && n ? ' full' : ''}` }, n ? `${d}/${n}` : '')));
  }
  const all = lessons.map(lessonProgress).reduce((a, b) => [a[0] + b[0], a[1] + b[1]], [0, 0]);
  toc.append(h('div', { class: 'total' }, `${all[0]} / ${all[1]} exercises & quizzes done`),
    h('button', { class: 'ghost small', onclick: () => { if (confirm('Clear all progress and edits?')) { localStorage.removeItem('moonlean-tutorial'); location.reload(); } } }, 'reset progress'));
}

function currentLesson() {
  const id = location.hash.slice(1);
  return lessons.find(l => l.id === id) ?? lessons[0];
}

async function renderLesson() {
  const l = currentLesson();
  lessonEl.innerHTML = '';
  lessonEl.append(h('h2', {}, l.title));
  for (const [i, b] of l.blocks.entries()) {
    const key = `${l.id}:${i}`;
    if (b.html) lessonEl.append(h('div', { class: 'prose', html: b.html }));
    if (b.rh) lessonEl.append(rhPanel());
    if (b.code !== undefined) lessonEl.append(playground(key, b.code, b.caption, b.env));
    if (b.ex) lessonEl.append(exercise(key, b.ex, renderToc, b.env));
    if (b.quiz) lessonEl.append(quiz(key, b.quiz, renderToc));
    if (b.surface) {
      const s = surface.find(x => x.name === b.surface);
      if (s) lessonEl.append(surfaceCard(s));
    }
    if (b.ndjson) lessonEl.append(await ndjsonCard(b.ndjson));
  }
  const idx = lessons.indexOf(l);
  lessonEl.append(h('div', { class: 'pager' },
    idx > 0 ? h('a', { href: `#${lessons[idx - 1].id}` }, `← ${lessons[idx - 1].title}`) : h('span'),
    idx < lessons.length - 1 ? h('a', { href: `#${lessons[idx + 1].id}` }, `${lessons[idx + 1].title} →`) : h('span')));
  renderToc();
  window.scrollTo(0, 0);
}

window.addEventListener('hashchange', () => { showTab('lessons'); renderLesson(); });

// ---------------------------------------------------------------- tabs

function showTab(name) {
  document.querySelectorAll('#tabs button').forEach(b => b.classList.toggle('active', b.dataset.tab === name));
  document.querySelectorAll('.tab').forEach(t => t.classList.toggle('active', t.id === name));
}
document.querySelectorAll('#tabs button').forEach(b => b.addEventListener('click', () => showTab(b.dataset.tab)));

// Explorer
const search = $('#search');
const results = $('#results');
const describe = $('#describe');
function doSearch() {
  if (!pg) return;
  results.innerHTML = '';
  const q = search.value.trim();
  if (!q) return;
  for (const n of JSON.parse(pg.search(q, 200))) {
    results.append(h('li', {}, h('a', { href: 'javascript:void 0', onclick: () => {
      const d = JSON.parse(pg.describe(n));
      describe.textContent = d.text ?? d.error;
    } }, n)));
  }
}
search.addEventListener('input', doSearch);
$('#exportFile').addEventListener('change', async e => { $('#exportText').value = await e.target.files[0].text(); });
$('#exportLoad').addEventListener('click', () => {
  const r = JSON.parse(pg.load_export($('#exportText').value));
  $('#exportOut').textContent = r.error ? `✗ ${r.error}` : `checked ${r.checked}, skipped ${r.skipped} (already present)` + (r.errors.length ? `\n${r.errors.length} rejected:\n` + r.errors.join('\n') : '');
});

// Scratchpad
$('#scratchHost').append(h('div', { class: 'prose', html: '<h2>Scratchpad</h2><p>A free-form editor on top of the prelude. Your code is saved in this browser.</p>' }),
  playground('scratch', `-- Anything goes. Try:
universe u
def comp.{a} (α : Sort a) (f : α → α) (g : α → α) : α → α := fun (x : α) => f (g x)
#check comp.{1} Nat Nat.succ Nat.succ
#steps comp.{1} Nat Nat.succ Nat.succ 0
#tree comp.{1}
#print Nat.rec`));

// ---------------------------------------------------------------- start

(async () => {
  try {
    surface = await (await fetch('surface.json')).json();
    $('#surfaceList').append(
      h('div', { class: 'prose', html: '<h2>Surface Lean → kernel terms</h2><p>Real output of Lean 4 (generated by <code>tutorial/lean/gen-surface.py</code> from <code>tutorial/lean/Surface.lean</code>) with <code>set_option pp.all true</code>: the elaborated declarations, with every implicit argument, instance and universe level shown.</p>' }),
      surface.map(surfaceCard));
  } catch { /* surface.json missing: lessons still work */ }
  await renderLesson();
  await boot();
})();
