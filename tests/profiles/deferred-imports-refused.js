// mode: module
// parse
// What Deferred Imports Evaluation has no syntax for: only a namespace is deferred, and `import.defer` is a call.
// also in a module: import defer { x } from 'm';
// also in a module: export defer * as x from 'm';
// also in a module: import def\u0065r * as x from 'm';
// also in sloppy code: import.defer;
// also in sloppy code: import.defer();
// also in sloppy code: new import.defer('m');
// also in sloppy code: import.defer(...x);
// also in sloppy code: import.d\u0065fer('m');
import defer x from 'm';
/* all:
is no program
*/
