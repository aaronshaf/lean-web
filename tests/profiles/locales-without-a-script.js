// A locale without its script has the data of the script that is the likely one in its region (ECMA-402 §9.1; UTS #35 Part 1, `#Likely_Subtags`), though the locale data have a file for each script and none for it: Chinese is written in
// Hant in Hong Kong, and Serbian in Latn in Montenegro.
const day = (tag) => new Intl.DateTimeFormat(tag, { month: 'long', weekday: 'long', timeZone: 'UTC' }).format(0);
for (const tag of ['zh-HK', 'zh-Hans-HK', 'zh-Hant-HK', 'zh-TW', 'zh-SG', 'sr-ME', 'sr-RS', 'sr-Cyrl-ME', 'uz-AF', 'pa-PK']) {
  log(tag, new Intl.DateTimeFormat(tag).resolvedOptions().locale, day(tag), new Intl.DisplayNames(tag, { type: 'region' }).of('DE'));
}
/* all:
"zh-HK" "zh-HK" "1月 星期四" "德國"
"zh-Hans-HK" "zh-Hans-HK" "一月 星期四" "德国"
"zh-Hant-HK" "zh-Hant-HK" "1月 星期四" "德國"
"zh-TW" "zh-TW" "1月 星期四" "德國"
"zh-SG" "zh-SG" "1月 星期四" "德国"
"sr-ME" "sr-ME" "januar četvrtak" "Njemačka"
"sr-RS" "sr-RS" "јануар четвртак" "Немачка"
"sr-Cyrl-ME" "sr-Cyrl-ME" "јануар четвртак" "Њемачка"
"uz-AF" "uz-AF" "Dey پنجشنبه" "DE"
"pa-PK" "pa-PK" "جنوری جمعرات" "DE"
*/
