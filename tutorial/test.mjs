// Runs every example and exercise solution in the lessons through the
// playground and checks that they succeed, and that exercise starters do not.
// Uses the JS build (`moon build --target js --release`) by default, or the
// wasm-gc build with `--wasm` (needs Node 24+ for the js-string builtins).
// Blocks in the Riemann hypothesis environment (`env: 'rh'`) run against
// tutorial/web/rh.ndjson.gz (built by tutorial/rh/build.sh), if it is there.
import fs from 'fs';
import zlib from 'zlib';
import path from 'path';
import { fileURLToPath } from 'url';
const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.join(here, '..');
const pg = process.argv.includes('--wasm')
  ? (await WebAssembly.instantiate(
      fs.readFileSync(path.join(root, '_build/wasm-gc/release/build/tutorial/playground/playground.wasm')),
      { spectest: { print_char() {} } },
      { builtins: ['js-string'], importedStringConstants: '_' })).instance.exports
  : await import(path.join(root, '_build/js/release/build/tutorial/playground/playground.js'));
const { lessons } = await import(path.join(here, 'web/lessons.js'));
const { prelude } = await import(path.join(here, 'web/prelude.js'));
pg.reset(360);
for (const f of prelude) {
  const r = JSON.parse(pg.load_export(fs.readFileSync(path.join(root, 'tests/lean', f + '.ndjson'), 'utf8')));
  if (r.errors.length) throw new Error(`${f}: ${r.errors[0]}`);
}
const rhFile = path.join(here, 'web/rh.ndjson.gz');
let rh = false, skipped = 0;
if (fs.existsSync(rhFile)) {
  const t0 = Date.now();
  const text = zlib.gunzipSync(fs.readFileSync(rhFile)).toString('utf8');
  const meta = JSON.parse(text.slice(0, text.indexOf('\n'))).meta;
  pg.select('rh');
  pg.stream_begin((meta.moonlean?.trusted ?? []).join('\n'));
  for (let i = 0; i < text.length; i += 1 << 20) {
    const err = pg.stream_feed(text.slice(i, i + (1 << 20)));
    if (err) throw new Error(`rh: ${err}`);
  }
  const r = JSON.parse(pg.stream_end());
  if (r.errors.length) throw new Error(`rh: ${r.errors[0]}`);
  pg.select('main');
  rh = true;
  console.log(`rh: ${r.added} declarations loaded in ${Date.now() - t0} ms`);
}
const surface = JSON.parse(fs.readFileSync(path.join(here, 'web/surface.json'), 'utf8'));
let bad = 0, n = 0;
const fail = (where, msg) => { bad++; console.log(`✗ ${where}\n  ${msg.replace(/\n/g, '\n  ')}`); };
let envName = 'main';
const errors = (src, strict) => {
  pg.select(envName);
  try {
    return JSON.parse(pg.run(src)).filter(r => r.status === 'error' || (strict && r.status !== 'ok'));
  } finally {
    pg.select('main');
  }
};
for (const l of lessons) l.blocks.forEach((b, i) => {
  const where = `${l.id}[${i}]`;
  envName = b.env ?? 'main';
  if (envName === 'rh' && !rh) { skipped++; return; }
  if (b.code !== undefined) {
    n++;
    for (const e of errors(b.code)) fail(where, `L${e.line} ${e.head}: ${e.out}`);
  }
  if (b.spine) {
    for (const sp of b.spine) {
      if (!rh) { skipped++; continue; }
      n++;
      envName = 'rh';
      for (const e of errors(sp.query)) fail(`${where} spine(${sp.name})`, `L${e.line} ${e.head}: ${e.out}`);
    }
  }
  if (b.ex) {
    n++;
    for (const e of errors(b.ex.solution + '\n' + b.ex.check, true)) fail(where + ' solution', `L${e.line} ${e.head}: ${e.out}`);
    if (errors(b.ex.starter + '\n' + b.ex.check, true).length === 0) fail(where + ' starter', 'the starter already passes');
  }
  if (b.surface && !surface.some(s => s.name === b.surface)) fail(where, `no surface example ${b.surface}`);
  if (b.quiz && !(b.quiz.answer < b.quiz.options.length)) fail(where, 'quiz answer out of range');
});
console.log(`${n} blocks checked, ${bad} failure(s)` + (skipped ? `, ${skipped} skipped (no rh.ndjson.gz)` : ''));
process.exit(bad ? 1 : 0);
