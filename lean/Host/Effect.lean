/-!
# Effects

Everything a run does to the world outside the program (spec 014 FR5). An environment has no other
way out: the operation that acts on the world logs the effect at the point its standard says it
happens.
-/

namespace Host

/-- What a request is for. Every way a page or a Node program reaches the network has one (spec 020 FR8, spec 021 FR7). -/
inductive RequestKind where
  /-- a request of the Fetch standard, with its destination and its initiator type as they are in the standard (Fetch §2.2.5):
  `fetch()` has the destination `""` and the initiator type `"fetch"`. A request without an initiator type has `""`. -/
  | fetch (destination initiatorType : String)
  /-- the opening handshake of a WebSocket -/
  | webSocket
  /-- a load that CSS may start, until CSS is modeled -/
  | cssMaybe
  /-- Node's `http`, `https` and `net` -/
  | socket
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Where a storage write goes. -/
inductive StorageArea where
  | localStorage
  | sessionStorage
  | cookie
  | indexedDB
deriving DecidableEq, Repr, Hashable, Inhabited

/-- The severity of a console message. -/
inductive Level where
  | debug
  | log
  | info
  | warn
  | error
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Where bytes are written. -/
inductive Stream where
  | stdout
  | stderr
  | file (path : String)
deriving DecidableEq, Repr, Hashable, Inhabited

/-- A change to the file system other than writing bytes. -/
inductive FsOp where
  | create
  | remove
  | rename (to : String)
  | mkdir
  | link (to : String)
  | setAttributes
deriving DecidableEq, Repr, Hashable, Inhabited

/-- `ByteArray` has no `Repr` in Lean's library; bytes are shown as a list of numbers. -/
instance : Repr ByteArray where
  reprPrec b _ := repr b.toList

/-- Something the run does to the world (spec 014 FR5). -/
inductive Effect where
  /-- a network request, logged when it starts -/
  | request (kind : RequestKind) (method : String) (url : String)
  /-- a connection without a request, or only the lookup of its name: `preconnect`, `dns-prefetch` (spec 020 FR8) -/
  | connection (origin : String)
  /-- the page leaves for another document -/
  | navigation (url : String)
  | storageWrite (area : StorageArea) (key : String)
  | console (level : Level) (text : String)
  | write (stream : Stream) (bytes : ByteArray)
  | fsChange (op : FsOp) (path : String)
  | processExit (code : Int)
  /-- anything else an environment does to the world, named -/
  | other (name : String) (detail : String)
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Whether the effect reaches the network. A navigation counts, since it loads a document, and so does a connection. -/
def Effect.isRequest : Effect → Bool
  | .request .. => true
  | .connection _ => true
  | .navigation _ => true
  | _ => false

end Host
