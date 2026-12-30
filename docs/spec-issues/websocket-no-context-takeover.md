# Whether a client may refuse a server that does not take its window over

**Clause**: RFC 7692, December 2015, §7.1.1.1, beside §7.

**What the text says.** §7.1.1.1 lets a server say, without being asked, that it starts each message with an empty window:

> A server MAY include the "server_no_context_takeover" extension parameter in an extension negotiation response even if the extension negotiation offer being accepted by the extension negotiation response didn't include the "server_no_context_takeover" extension parameter.

§7 lets a client end the connection when it "does not support the configuration that the response represents".

**The problem.** Nothing says that a client has to support that parameter. So a client and a server can both follow the text, and never get a connection.

**A response.** `Sec-WebSocket-Extensions: permessage-deflate; server_no_context_takeover`, to an offer that has only `permessage-deflate`.

**What the transcription does.** A client takes every response that a server may give, as erratum 4982 says: `Compression.Deflate.supports` is about the other parameters alone, and `Compression.Deflate.supports_answers` says so of all of them. The messages of such a server need no window from before, and a client that keeps one reads them all the same.

**What the browsers do.** Node 26.15.1 (undici), Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 all open the connection and read the messages, on Dec 29 2026. All four keep the window: a second message that copies from the first one is read, though the server had said that it would not write one.

**Known elsewhere.** Erratum 4982 of the RFC Editor is about this place, and is reported. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
