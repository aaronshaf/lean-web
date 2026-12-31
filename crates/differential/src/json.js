// What the lines about JSON use (`json.rs`). Each has one text, and says what `JSON.parse` makes of it: *SyntaxError*, or every value from the inside to the outside, as the function that it calls for each
// gets them, with the part of the text that it was made from. That is the text's parse tree: ECMA-262 says of each value which node it is from (§25.5.2.3).
var units = (text) => {
  let shown = '';
  for (let i = 0; i < text.length; i += 1) {
    const unit = text.charCodeAt(i);
    shown += unit > 32 && unit < 127 ? text[i] : `<${unit.toString(16)}>`;
  }
  return shown;
};
var kind = (value) => {
  if (typeof value === 'number') return `n${Object.is(value, -0) ? '-0' : value}`;
  if (typeof value === 'string') return `s${units(value)}`;
  if (value === null || typeof value === 'boolean') return String(value);
  return Array.isArray(value) ? `[${value.length}]` : `{${Object.keys(value).length}}`;
};
var tree = (text) => {
  // With a function to call, JavaScriptCore gives up a text that is too deep for its stack before it knows whether it is one (docs/open-points.md).
  JSON.parse(text);
  const all = [];
  JSON.parse(text, (key, value, { source }) => {
    all.push(`${units(key)}=${kind(value)}${source === undefined ? '' : `~${units(source)}`}`);
    return value;
  });
  return all.join(' ');
};
