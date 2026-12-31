// not yet: javascriptcore
// `delete object[key]` has the object before it evaluates the key (§13.3.2.1, §13.5.1.2). JavaScriptCore looks at the variable once more behind the key, so a key that assigns to it deletes from the new object.
// It has the first one when another function uses the variable, and it asks for the text of the key later still, as it should.
const left = (code) => {
  const first = { a: 1 }, second = { a: 1 };
  new Function('first', 'second', code)(first, second);
  return `${'a' in first ? 'second' : 'first'}`;
};
log('a variable', left('let object = first; delete object[(object = second, "a")];'), left('let object = first; delete object?.[(object = second, "a")];'));
log('a parameter', left('delete first[(first = second, "a")];'), left('((object) => { delete object[(object = second, "a")]; })(first);'));
log('that a function uses', left('let object = first; const get = () => object; delete object[(object = second, "a")];'));
log('the text of the key', left('let object = first; delete object[{ toString() { object = second; return "a"; } }];'));
log('a property', left('const own = { object: first }; delete own.object[(own.object = second, "a")];'));
/* v8, spidermonkey, test262:
"a variable" "first" "first"
"a parameter" "first" "first"
"that a function uses" "first"
"the text of the key" "first"
"a property" "first"
javascriptcore:
"a variable" "second" "second"
"a parameter" "second" "second"
"that a function uses" "first"
"the text of the key" "first"
"a property" "first"
*/
