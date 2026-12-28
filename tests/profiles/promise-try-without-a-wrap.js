// mode: strict
// not yet: spidermonkey, javascriptcore
// After ES2026, Promise.try resolves with a promise that the function gives as it is, which takes fewer jobs.
let jobs = 0;
const count = () => {
  jobs += 1;
  if (jobs < 9) Promise.resolve().then(count);
};
Promise.try(async () => { }).then(() => log('after', jobs));
count();
/* v8, test262:
"after" 3
spidermonkey, javascriptcore:
"after" 1
*/
