// not yet: javascriptcore
// Both ends of a range are one number when they are written the same (ECMA-402 §16.5.19, step 4), as minus zero and zero are without their signs. JavaScriptCore says so of the two Numbers, and not of the Strings.
const range = (signDisplay, from, to) => new Intl.NumberFormat('en', { signDisplay }).formatRange(from, to);
for (const signDisplay of ['auto', 'always', 'never', 'exceptZero', 'negative']) log(signDisplay, range(signDisplay, '-0', '0'), range(signDisplay, -0, 0));
/* v8, spidermonkey, test262:
"auto" "-0 – 0" "-0 – 0"
"always" "-0 – +0" "-0 – +0"
"never" "~0" "~0"
"exceptZero" "~0" "~0"
"negative" "~0" "~0"
javascriptcore:
"auto" "-0 – 0" "-0 – 0"
"always" "-0 – +0" "-0 – +0"
"never" "0–0" "~0"
"exceptZero" "0–0" "~0"
"negative" "0–0" "~0"
*/
