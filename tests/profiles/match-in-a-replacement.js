// Which match the function that `replace` calls finds in `RegExp`: by the text all matches are found first, and so it is the last one each time.
const state = () => ['lastMatch', 'leftContext', '$1'].map((name) => RegExp[name]).join('|');
const seen = (pattern, text = 'abcab') => { const found = []; try { /(seed)/.exec('seed'); text.replace(pattern, () => { found.push(state()); return '-'; }); found.push('after ' + state()); } catch (error) { found.push(error.name); } return found.join(); };
log('global', seen(/(b)(c)?/g));
log('one', seen(/(b)/));
log('sticky', seen(/(a)|(b)/gy));
log('of nothing', seen(/()/g, 'ab'));
log('unicode', seen(/(.)/gu, 'a\u{1F600}'));
log('replaceAll', (() => { const found = []; 'abab'.replaceAll(/(b)/g, () => { found.push(state()); return ''; }); return found.join(); })());
log('by itself', (() => { const found = []; /(b)/g[Symbol.replace]('abab', () => { found.push(state()); return ''; }); return found.join(); })());
log('to a string', (() => { const found = []; 'abab'.replace(/(b)/g, () => ({ toString() { found.push(state()); return ''; } })); return found.join(); })());
log('a match within', (() => { const found = []; 'abab'.replace(/(b)/g, () => { found.push(state()); /(q)/.exec('pqr'); found.push(state()); return ''; }); return found.join(); })());
// One that a program has changed, and one of a subclass.
log('with a property', seen(Object.assign(/(b)/g, { x: 1 })));
log('not extensible', seen(Object.preventExtensions(/(b)/g)));
log('with its own exec', seen(Object.assign(/(b)/g, { exec: RegExp.prototype.exec })));
log('another prototype', seen(Object.setPrototypeOf(/(b)/g, Object.create(RegExp.prototype))));
// `RegExp.prototype` with something else in it.
const { get } = Object.getOwnPropertyDescriptor(RegExp.prototype, 'flags');
Object.defineProperty(RegExp.prototype, 'extra', { value: 1, configurable: true });
log('one more', seen(/(b)/g));
Object.defineProperty(RegExp.prototype, 'flags', { get() { return get.call(this); } });
log('another getter', seen(/(b)/g));
/* v8, test262:
"global" "b|abca|b,b|abca|b,after b|abca|b"
"one" "b|a|b,after b|a|b"
"sticky" "b|a|,b|a|,after b|a|"
"of nothing" "|ab|,|ab|,|ab|,after |ab|"
"unicode" "😀|a|😀,😀|a|😀,after 😀|a|😀"
"replaceAll" "b|aba|b,b|aba|b"
"by itself" "b|aba|b,b|aba|b"
"to a string" "b|aba|b,b|aba|b"
"a match within" "b|aba|b,q|p|q,q|p|q,q|p|q"
"with a property" "b|abca|b,b|abca|b,after b|abca|b"
"not extensible" "b|abca|b,b|abca|b,after b|abca|b"
"with its own exec" "b|abca|b,b|abca|b,after b|abca|b"
"another prototype" "b|abca|b,b|abca|b,after b|abca|b"
"one more" "b|abca|b,b|abca|b,after b|abca|b"
"another getter" "b|abca|b,b|abca|b,after b|abca|b"
spidermonkey:
"global" "bc|a|b,b|abca|b,after b|abca|b"
"one" "b|a|b,after b|a|b"
"sticky" "a||a,b|a|,after b|a|"
"of nothing" "||,|a|,|ab|,after |ab|"
"unicode" "a||a,😀|a|😀,after 😀|a|😀"
"replaceAll" "b|a|b,b|aba|b"
"by itself" "b|a|b,b|aba|b"
"to a string" "b|a|b,b|aba|b"
"a match within" "b|a|b,q|p|q,b|aba|b,q|p|q"
"with a property" "b|abca|b,b|abca|b,after b|abca|b"
"not extensible" "b|abca|b,b|abca|b,after b|abca|b"
"with its own exec" "b|abca|b,b|abca|b,after b|abca|b"
"another prototype" "b|abca|b,b|abca|b,after b|abca|b"
"one more" "b|a|b,b|abca|b,after b|abca|b"
"another getter" "b|abca|b,b|abca|b,after b|abca|b"
javascriptcore:
"global" "bc|a|b,b|abca|b,after b|abca|b"
"one" "b|a|b,after b|a|b"
"sticky" "a||a,b|a|,after b|a|"
"of nothing" "||,|a|,|ab|,after |ab|"
"unicode" "a||a,😀|a|😀,after 😀|a|😀"
"replaceAll" "b|a|b,b|aba|b"
"by itself" "b|aba|b,b|aba|b"
"to a string" "b|a|b,b|aba|b"
"a match within" "b|a|b,q|p|q,b|aba|b,q|p|q"
"with a property" "b|abca|b,b|abca|b,after b|abca|b"
"not extensible" "b|abca|b,b|abca|b,after b|abca|b"
"with its own exec" "b|abca|b,b|abca|b,after b|abca|b"
"another prototype" "b|abca|b,b|abca|b,after b|abca|b"
"one more" "b|a|b,b|abca|b,after b|abca|b"
"another getter" "b|abca|b,b|abca|b,after b|abca|b"
*/
