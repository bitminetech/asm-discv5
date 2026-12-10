import EthLib.Networking.Enr.Address
import Reference.Discv5EntrySet

namespace Discv5.SetEndpoint

open EthLib.Networking.Enr

/-- The local operation writes the pairs for one endpoint. Zero is the ABI
sentinel for an unspecified UDP port. Existing keys for the other address
family do not participate in this single-endpoint serialization. -/
def endpoint (ip : Vector UInt8 n) (port : UInt16) : Endpoint n :=
  ⟨ip, none, if port = 0 then none else some port, none⟩

def ipv4Entries (ip : Vector UInt8 4) (port : UInt16) : List Discv5.EntrySet.Entry :=
  (endpointPairs (some (endpoint ip port)) none).filterMap fun (key, value) =>
    match value with
    | .bytes bytes => some ⟨key.data.toList, bytes.data.toList⟩
    | .list _ => none

def ipv6Entries (ip : Vector UInt8 16) (port : UInt16) : List Discv5.EntrySet.Entry :=
  (endpointPairs none (some (endpoint ip port))).filterMap fun (key, value) =>
    match value with
    | .bytes bytes => some ⟨key.data.toList, bytes.data.toList⟩
    | .list _ => none

/-- Perform both entry updates in order, retaining any successful update.
The enclosing record-change operation owns rollback when either update fails. -/
def update (table : List Discv5.EntrySet.Entry) (writes : List Discv5.EntrySet.Entry) :
    Bool × List Discv5.EntrySet.Entry :=
  writes.foldl (fun (failed, table) entry =>
    let (outcome, next) := Discv5.EntrySet.update table entry
    (failed || decide (outcome = .full), next)) (false, table)

end Discv5.SetEndpoint
