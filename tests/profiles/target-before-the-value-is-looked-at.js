// not yet: v8
// A pattern for an object looks first whether there is an object to take apart (§13.15.5.2), and then at its targets. V8 evaluates the first target before.
const seen = (pattern, value) => {
  const out = [];
  try { new Function('out', `let o; (${pattern} = ${value});`)(out); } catch (error) { out.push(error.name); }
  return out.join();
};
for (const value of ['undefined', 'null']) {
  log(seen("{ a: (out.push('target'), {}).x }", value), seen("{ ...(out.push('rest'), {}).x }", value), seen("{ [out.push('name')]: o }", value), seen("[(out.push('target'), {}).x]", value));
  log(seen("{ a: { b: (out.push('inner'), {}).x } }", `{ a: ${value} }`), seen("{ a: o, b: (out.push('second'), {}).x }", value));
}
/* v8:
"target,TypeError" "rest,TypeError" "TypeError" "TypeError"
"inner,TypeError" "TypeError"
"target,TypeError" "rest,TypeError" "TypeError" "TypeError"
"inner,TypeError" "TypeError"
spidermonkey, javascriptcore, test262:
"TypeError" "TypeError" "TypeError" "TypeError"
"TypeError" "TypeError"
"TypeError" "TypeError" "TypeError" "TypeError"
"TypeError" "TypeError"
*/
