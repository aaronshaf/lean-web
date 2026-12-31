// The last match, which `RegExp` has in its properties (RegExp Legacy Features). The three engines keep it, and each departs from the text in its own way.
const attempt = (run) => { try { return JSON.stringify(run()); } catch (error) { return error.name; } };
const names = ['input', '$_', 'lastMatch', '$&', 'lastParen', '$+', 'leftContext', '$`', 'rightContext', "$'", '$1', '$2', '$9', 'multiline', '$*'];
const flags = (name) => { const it = Object.getOwnPropertyDescriptor(RegExp, name); return it ? (it.get ? 'g' : '') + (it.set ? 's' : '') + (it.enumerable ? 'e' : '') + (it.configurable ? 'c' : '') : '-'; };
const all = () => ['input', 'lastMatch', 'lastParen', 'leftContext', 'rightContext', '$1', '$2', '$3', '$9'].map((name) => attempt(() => RegExp[name])).join();
log('properties', names.map(flags).join());
log('before a match', attempt(() => RegExp.lastMatch), attempt(() => RegExp.$1), attempt(() => RegExp.input));
/(b)(c)?(d)/.exec('abdefg');
log('groups', all());
/x/.exec('abc');
log('no match', all());
/(1)(2)(3)(4)(5)(6)(7)(8)(9)(0)(a)/.exec('-1234567890a-');
log('eleven groups', all());
/(?<year>\d+)/dv.exec('in 2026');
log('today\'s flags', all());
// What else matches, and who sees it.
'a1b2'.split(/(\d)/); log('split', all());
'a1b2'.match(/(\d)/g); log('match', all());
'a1b2'.search(/(b)/); log('search', all());
'abcabc'.replace(/(b)/g, 'x'); log('replace', all());
class Other extends RegExp { }
new Other('(m)').exec('lmn'); log('a subclass', all());
/(m)/.exec('lmn');
log('asked by a subclass', attempt(() => Other.$1), attempt(() => Other.input));
RegExp.prototype.exec.call(Reflect.construct(RegExp, ['(r)'], Object), 'r'); log('another target', all());
/(m)/.exec('lmn');
log('getters of anything', attempt(() => Object.getOwnPropertyDescriptor(RegExp, '$1').get.call({})), attempt(() => Object.getOwnPropertyDescriptor(RegExp, 'input').get.call(undefined)));
// The setters.
RegExp.input = 5;
log('input', attempt(() => RegExp.input), attempt(() => RegExp.$_), attempt(() => RegExp.lastMatch));
log('a symbol', attempt(() => { RegExp.input = Symbol(); return 'set'; }));
log('strict', attempt(() => { 'use strict'; RegExp.$1 = 'other'; return RegExp.$1; }), Reflect.set(RegExp, 'lastMatch', 'other'));
log('its result', String(Object.getOwnPropertyDescriptor(RegExp, '$_').set.call(RegExp, 7)));
log('multiline', attempt(() => { RegExp.multiline = 'yes'; return [RegExp.multiline, RegExp['$*'], /^b/.test('a\nb')]; }));
// `compile`.
log('compile', attempt(() => String(/a/.compile('b', 'g'))), attempt(() => String(new Other('a').compile('b'))), attempt(() => String(RegExp.prototype.compile.call(Reflect.construct(RegExp, ['a'], Object), 'b')) !== ''));
log('delete', Reflect.deleteProperty(RegExp, '$1'), '$1' in RegExp);
/* v8:
"properties" "gsc,gsc,gsc,gsc,gsc,gsc,gsc,gsc,gsc,gsc,gsc,gsc,gsc,-,-"
"before a match" "\"\"" "\"\"" "\"\""
"groups" "\"abdefg\",\"bd\",\"d\",\"a\",\"efg\",\"b\",\"\",\"d\",\"\""
"no match" "\"abdefg\",\"bd\",\"d\",\"a\",\"efg\",\"b\",\"\",\"d\",\"\""
"eleven groups" "\"-1234567890a-\",\"1234567890a\",\"a\",\"-\",\"-\",\"1\",\"2\",\"3\",\"9\""
"today's flags" "\"in 2026\",\"2026\",\"2026\",\"in \",\"\",\"2026\",\"\",\"\",\"\""
"split" "\"a1b2\",\"2\",\"2\",\"a1b\",\"\",\"2\",\"\",\"\",\"\""
"match" "\"a1b2\",\"2\",\"2\",\"a1b\",\"\",\"2\",\"\",\"\",\"\""
"search" "\"a1b2\",\"b\",\"b\",\"a1\",\"2\",\"b\",\"\",\"\",\"\""
"replace" "\"abcabc\",\"b\",\"b\",\"abca\",\"c\",\"b\",\"\",\"\",\"\""
"a subclass" "\"lmn\",\"m\",\"m\",\"l\",\"n\",\"m\",\"\",\"\",\"\""
"asked by a subclass" "\"m\"" "\"lmn\""
"another target" "\"r\",\"r\",\"r\",\"\",\"\",\"r\",\"\",\"\",\"\""
"getters of anything" "\"m\"" "\"lmn\""
"input" "\"5\"" "\"5\"" "\"m\""
"a symbol" "TypeError"
"strict" "\"m\"" true
"its result" "undefined"
"multiline" "[\"yes\",null,false]"
"compile" "\"/b/g\"" "\"/b/\"" "true"
"delete" true false
spidermonkey:
"properties" "gse,gs,ge,g,ge,g,ge,g,ge,g,ge,ge,ge,-,-"
"before a match" undefined "\"\"" "\"\""
"groups" "\"abdefg\",\"bd\",\"d\",\"a\",\"efg\",\"b\",\"\",\"d\",\"\""
"no match" "\"abdefg\",\"bd\",\"d\",\"a\",\"efg\",\"b\",\"\",\"d\",\"\""
"eleven groups" "\"-1234567890a-\",\"1234567890a\",\"a\",\"-\",\"-\",\"1\",\"2\",\"3\",\"9\""
"today's flags" "\"in 2026\",\"2026\",\"2026\",\"in \",\"\",\"2026\",\"\",\"\",\"\""
"split" "\"a1b2\",\"2\",\"2\",\"a1b\",\"\",\"2\",\"\",\"\",\"\""
"match" "\"a1b2\",\"2\",\"2\",\"a1b\",\"\",\"2\",\"\",\"\",\"\""
"search" "\"a1b2\",\"b\",\"b\",\"a1\",\"2\",\"b\",\"\",\"\",\"\""
"replace" "\"abcabc\",\"b\",\"b\",\"abca\",\"c\",\"b\",\"\",\"\",\"\""
"a subclass" "\"lmn\",\"m\",\"m\",\"l\",\"n\",\"m\",\"\",\"\",\"\""
"asked by a subclass" "\"m\"" "\"lmn\""
"another target" "\"r\",\"r\",\"r\",\"\",\"\",\"r\",\"\",\"\",\"\""
"getters of anything" "\"m\"" "\"lmn\""
"input" "\"5\"" "\"5\"" "\"m\""
"a symbol" "TypeError"
"strict" "TypeError" false
"its result" "7"
"multiline" "[\"yes\",null,false]"
"compile" "\"/b/g\"" "\"/b/\"" "true"
"delete" false true
javascriptcore:
"properties" "gsc,gsc,gc,gc,gc,gc,gc,gc,gc,gc,gc,gc,gc,gsc,gsc"
"before a match" "\"\"" "\"\"" "\"\""
"groups" "\"abdefg\",\"bd\",\"d\",\"a\",\"efg\",\"b\",\"\",\"d\",\"\""
"no match" "\"abdefg\",\"bd\",\"d\",\"a\",\"efg\",\"b\",\"\",\"d\",\"\""
"eleven groups" "\"-1234567890a-\",\"1234567890a\",\"a\",\"-\",\"-\",\"1\",\"2\",\"3\",\"9\""
"today's flags" "\"in 2026\",\"2026\",\"2026\",\"in \",\"\",\"2026\",\"\",\"\",\"\""
"split" "\"a1b2\",\"2\",\"2\",\"a1b\",\"\",\"2\",\"\",\"\",\"\""
"match" "\"a1b2\",\"2\",\"2\",\"a1b\",\"\",\"2\",\"\",\"\",\"\""
"search" "\"a1b2\",\"b\",\"b\",\"a1\",\"2\",\"b\",\"\",\"\",\"\""
"replace" "\"abcabc\",\"b\",\"b\",\"abca\",\"c\",\"b\",\"\",\"\",\"\""
"a subclass" "\"lmn\",\"m\",\"m\",\"l\",\"n\",\"m\",\"\",\"\",\"\""
"asked by a subclass" "TypeError" "TypeError"
"another target" "\"r\",\"r\",\"r\",\"\",\"\",\"r\",\"\",\"\",\"\""
"getters of anything" "TypeError" "TypeError"
"input" "\"5\"" "\"5\"" "\"m\""
"a symbol" "TypeError"
"strict" "TypeError" false
"its result" "undefined"
"multiline" "[true,true,false]"
"compile" "\"/b/g\"" "TypeError" "TypeError"
"delete" true false
test262:
"properties" "gsc,gsc,gc,gc,gc,gc,gc,gc,gc,gc,gc,gc,gc,-,-"
"before a match" "\"\"" "\"\"" "\"\""
"groups" "\"abdefg\",\"bd\",\"d\",\"a\",\"efg\",\"b\",\"\",\"d\",\"\""
"no match" "\"abdefg\",\"bd\",\"d\",\"a\",\"efg\",\"b\",\"\",\"d\",\"\""
"eleven groups" "\"-1234567890a-\",\"1234567890a\",\"a\",\"-\",\"-\",\"1\",\"2\",\"3\",\"9\""
"today's flags" "\"in 2026\",\"2026\",\"2026\",\"in \",\"\",\"2026\",\"\",\"\",\"\""
"split" "\"a1b2\",\"2\",\"2\",\"a1b\",\"\",\"2\",\"\",\"\",\"\""
"match" "\"a1b2\",\"2\",\"2\",\"a1b\",\"\",\"2\",\"\",\"\",\"\""
"search" "\"a1b2\",\"b\",\"b\",\"a1\",\"2\",\"b\",\"\",\"\",\"\""
"replace" "\"abcabc\",\"b\",\"b\",\"abca\",\"c\",\"b\",\"\",\"\",\"\""
"a subclass" "TypeError,TypeError,TypeError,TypeError,TypeError,TypeError,TypeError,TypeError,TypeError"
"asked by a subclass" "TypeError" "TypeError"
"another target" "TypeError,TypeError,TypeError,TypeError,TypeError,TypeError,TypeError,TypeError,TypeError"
"getters of anything" "TypeError" "TypeError"
"input" "\"5\"" "\"5\"" "\"m\""
"a symbol" "TypeError"
"strict" "TypeError" false
"its result" "undefined"
"multiline" "[\"yes\",null,false]"
"compile" "\"/b/g\"" "TypeError" "TypeError"
"delete" true false
*/
