import Net.Run.Tls

/-!
# The program that answers about protocols

`lean-web-net` answers a line of JSON for each line of JSON (spec 069 FR21). `Net.Run.Tls` says what there is to ask for.
-/

def main : IO UInt32 := Protocol.serveFrom {} Net.Run.respond
