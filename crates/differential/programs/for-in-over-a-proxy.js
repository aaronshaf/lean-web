// mode: strict
// differs: V8, JavaScriptCore
// They ask for the prototype before they ask for the properties. The standard leaves the order open when there is a
// Proxy (§14.7.5.9).
for (const key in trace('object', { x: 1 }));
