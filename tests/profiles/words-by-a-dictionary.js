// not yet: v8, spidermonkey, javascriptcore
// Where words end in a text without spaces (ECMA-402 §19.8.1 leaves it to the implementation). By the rules of the locale data alone each letter of Thai, Lao, Khmer or Burmese with its marks is a piece, and so is each
// ideograph, but in Japanese all ideographs that stand behind each other are one. The engines find words in them.
const pieces = (locale, text) => [...new Intl.Segmenter(locale, { granularity: 'word' }).segment(text)].map((s) => s.segment).join('|');
log(pieces('th', '\u0E2A\u0E27\u0E31\u0E2A\u0E14\u0E35\u0E04\u0E23\u0E31\u0E1A'));
log(pieces('zh', '\u6211\u4EEC\u559C\u6B22\u8BFB\u4E66'), pieces('zh', '\u6771\u4EAC\u90FD\u5E81\u306E\u9AD8\u3055'), pieces('ja', '\u6771\u4EAC\u90FD\u5E81\u306E\u9AD8\u3055'));
log(pieces('lo', '\u0EAA\u0EB0\u0E9A\u0EB2\u0E8D\u0E94\u0EB5'), pieces('km', '\u179F\u17BD\u179F\u17D2\u178F\u17B8'), pieces('my', '\u1019\u1004\u103A\u1039\u1002\u101C\u102C\u1015\u102B'));
/* v8, javascriptcore:
"สวัสดี|ครับ"
"我们|喜欢|读书" "東京|都庁|の|高|さ" "東京|都庁|の|高|さ"
"ສະບາຍດີ" "សួស្តី" "မင်္ဂလာ|ပါ"
spidermonkey:
"สวัส|ดี|ครับ"
"我们|喜欢|读书" "東京|都庁|の|高|さ" "東京|都庁|の|高|さ"
"ສະບາຍ|ດີ" "សួស្តី" "မင်္ဂလာ|ပါ"
test262:
"ส|วั|ส|ดี|ค|รั|บ"
"我|们|喜|欢|读|书" "東|京|都|庁|の|高|さ" "東京都庁|の|高|さ"
"ສ|ະ|ບ|າ|ຍ|ດີ" "សួ|ស្|តី" "မ|င်္|ဂ|လာ|ပါ"
*/
