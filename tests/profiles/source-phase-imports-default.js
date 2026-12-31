// mode: module
// parse
// `source` is no reserved word: with nothing behind it, it is the name of a default import.
// also in a module: import source, { x } from 'm';
// also in a module: import source, * as x from 'm';
// also in a module: import { source } from 'm';
// also in a module: import * as source from 'm';
import source from 'm';
/* all:
is a program
*/
