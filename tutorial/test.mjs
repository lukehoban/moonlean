// Runs every example and exercise solution in the lessons through the
// playground and checks that they succeed, and that exercise starters do not.
// Uses the JS build (`moon build --target js --release`) by default, or the
// wasm-gc build with `--wasm` (needs Node 24+ for the js-string builtins).
import fs from 'fs';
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
const surface = JSON.parse(fs.readFileSync(path.join(here, 'web/surface.json'), 'utf8'));
let bad = 0, n = 0;
const fail = (where, msg) => { bad++; console.log(`✗ ${where}\n  ${msg.replace(/\n/g, '\n  ')}`); };
const errors = (src, strict) => JSON.parse(pg.run(src)).filter(r => r.status === 'error' || (strict && r.status !== 'ok'));
for (const l of lessons) l.blocks.forEach((b, i) => {
  const where = `${l.id}[${i}]`;
  if (b.code !== undefined) {
    n++;
    for (const e of errors(b.code)) fail(where, `L${e.line} ${e.head}: ${e.out}`);
  }
  if (b.ex) {
    n++;
    for (const e of errors(b.ex.solution + '\n' + b.ex.check, true)) fail(where + ' solution', `L${e.line} ${e.head}: ${e.out}`);
    if (errors(b.ex.starter + '\n' + b.ex.check, true).length === 0) fail(where + ' starter', 'the starter already passes');
  }
  if (b.surface && !surface.some(s => s.name === b.surface)) fail(where, `no surface example ${b.surface}`);
  if (b.quiz && !(b.quiz.answer < b.quiz.options.length)) fail(where, 'quiz answer out of range');
});
console.log(`${n} blocks checked, ${bad} failure(s)`);
process.exit(bad ? 1 : 0);
