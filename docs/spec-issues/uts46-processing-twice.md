# A slip in UTS #46

**Clause**: UTS #46, version 18.0.0, §4, the fourth sentence of the paragraph behind the steps that says what a domain without an error is. It is in version 17.0.0, too.

**What the text says.** That the processing of §4 changes nothing more when it gets what it gave. The words of the text are not here (spec 003 FR14).

**The problem.** With transitional processing that isn't so. A label in Punycode is converted and checked without being mapped, by step 4, so it keeps a character with the status “deviation”: `ß`, the final sigma, U+200C and U+200D. The second time the label is text, and step 1 maps what it has, or takes it out.

| A domain | Once | Twice |
|---|---|---|
| `xn--fa-hia.de` | `faß.de` | `fass.de` |
| `xn--nxasmm1c` | `βόλος` | `βόλοσ` |
| `xn--ab-fsf014u` | U+0061 U+094D U+200D U+0062 | U+0061 U+094D U+0062 |

In `IdnaTestV2.txt` of 18.0.0 are 6,396 domains. With transitional processing 932 of them have no error, and 29 of these change the second time; in the file of 17.0.0 it is 29 of 921. Without transitional processing none of 720 and 711 does.

**A program.** The URL Standard asks for the processing without the flag, so a page doesn't show it:

```js
console.log(new URL("https://xn--fa-hia.de/").host, new URL("https://faß.de/").host);
```

**What engines do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `xn--fa-hia.de xn--fa-hia.de` (Dec 31 2026), as the text has it without the flag.

**What the transcription does.** The steps. `Unicode.IdnaTest.processing_again` has a domain that changes with the flag, and some that don't without it.

**Known elsewhere.** Not searched yet; that comes before anything is reported (spec 002 FR8).
