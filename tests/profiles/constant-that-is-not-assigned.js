// not yet: spidermonkey
// A logical assignment that has nothing to do leaves a constant alone (§13.15.2). SpiderMonkey throws where it looks for the name when the program runs: inside of a `with`, in an `eval`, and in a function
// that has one.
for (const code of ['const a = 1; a ??= 2;', 'const a = 1; with ({}) { a ??= 2; }', 'const a = 1; eval("a ||= 2");', 'const a = 1; (() => { a ??= 2; eval(""); })();']) {
  try { new Function(code)(); log('nothing to do'); } catch (error) { log(error.name); }
}
/* v8, javascriptcore, test262:
"nothing to do"
"nothing to do"
"nothing to do"
"nothing to do"
spidermonkey:
"nothing to do"
"TypeError"
"TypeError"
"TypeError"
*/
