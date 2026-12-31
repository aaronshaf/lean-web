// mode: module
// parse
// What Source Phase Imports has no syntax for: only one binding has a source, with no attributes, and `import.source` is a call with one argument.
// also in a module: import source { x } from 'm';
// also in a module: import source * as x from 'm';
// also in a module: import source x from 'm' with { type: 'json' };
// also in a module: import source 'm';
// also in a module: import s\u006Furce x from 'm';
// also in a module: import source x from 'm'; let x;
// also in a module: import source eval from 'm';
// also in a module: export source x from 'm';
// also in sloppy code: import.source;
// also in sloppy code: import.source();
// also in sloppy code: import.source('m', {});
// also in sloppy code: import.source('m', );
// also in sloppy code: new import.source('m');
// also in sloppy code: import.source(...x);
// also in sloppy code: import.s\u006Furce('m');
// also in sloppy code: import.source`m`;
import source x, { y } from 'm';
/* all:
is no program
*/
