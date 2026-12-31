import Compression.Bytes
import Net.Wire.Codec

/-!
# The name of a server in the handshake

What stands in `server_name` (RFC 6066, 3).
-/

namespace Net.Tls

/-- The name of a server in `server_name`: ""HostName" contains the fully qualified DNS hostname of the server, as understood by
the client. The hostname is represented as a byte string using ASCII encoding without a trailing dot", and "[l]iteral IPv4 and
IPv6 addresses are not permitted" (RFC 6066, 3). -/
def hostName? (host : Bytes) (isAddress : Bool) : Option Bytes :=
  let name := if host[host.size - 1]? == some 0x2e then host.extract 0 (host.size - 1) else host
  if isAddress || name.isEmpty then none else some name

end Net.Tls
