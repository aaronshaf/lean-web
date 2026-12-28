// mode: strict
// parse
// not yet: javascriptcore
// A comment like those of HTML can stand wherever a line can end (§B.1.1). JavaScriptCore refuses it between the name
// of a label and its colon, and after `continue` and `break` where a semicolon follows.
// also: a<!--⏎:a
// also: a⏎-->⏎:a
// also: do continue⏎-->⏎;while(a)
// also: do break⏎-->⏎;while(a)
a // a line
--> and another
: 1;
/* v8, spidermonkey, test262:
is a program
javascriptcore:
is no program
*/
