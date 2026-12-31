// not yet: javascriptcore
// A function that gets its name from a computed key has it from the start (§13.2.5.5, §10.2.9), and `bind` reads it (§20.2.3.2). In JavaScriptCore the bound function has no name when nothing has
// read or listed the properties of the function before, and for a getter that is built in it lacks `get`.
const key = 'a' + 'b';
const make = () => ({ [key]() { }, [key + 'c']: () => 0 });
log(make().ab.bind().name, make().abc.bind().name, make().ab.name);
const read = make().ab;
Object.getOwnPropertyNames(read);
log(read.bind().name);
log(Object.getOwnPropertyDescriptor(DataView.prototype, 'buffer').get.bind().name);
/* v8, spidermonkey, test262:
"bound ab" "bound abc" "ab"
"bound ab"
"bound get buffer"
javascriptcore:
"bound " "bound " "ab"
"bound "
"bound buffer"
*/
