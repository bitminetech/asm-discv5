import Reference.Discv5NodeAddProvenance
import Reference.Discv5ENRDecodeEthLib

namespace Discv5.OnAddNode

open EthLib.Networking.Enr (Enr)
open Discv5.ENRDecode (CheckedRecord checkV4Using referenceUsing)
open Discv5.ENREndpoint (RecordFields nativeIPv4 nativePort addressWord)

abbrev Decompress := List UInt8 → Option (List UInt8)
abbrev Verify := List UInt8 → List UInt8 → List UInt8 → Bool

/-- The two native address words are copied in little-endian memory order. -/
def fields (r : CheckedRecord) : RecordFields where
  presence := BitVec.ofNat 64 r.presence
  ip4 := (r.ipv4.map nativeIPv4).getD 0
  port4 := (r.udp4.map nativePort).getD 0
  ip6Low := (r.ipv6.map fun ip => addressWord ip.toArray 0 8).getD 0
  ip6High := (r.ipv6.map fun ip => addressWord ip.toArray 8 8).getD 0
  port6 := (r.udp6.map nativePort).getD 0

/-- Keep the complete authenticated record and the event's original bytes.
The node ID is interpreted in network byte order. -/
def routed (wire : ByteArray) (r : CheckedRecord) (size : r.publicKey.size = 33) :
    NodeAdd.CheckedRecord :=
  ⟨r.record, BitVec.ofNat 256 (NodeAdd.bigEndianNat r.nodeId.toArray.toList),
    ⟨r.publicKey.data, size⟩, wire.data.toList⟩

/-- Only a successful v4 check selects a record for the table. The scratch
allocation is private and its capacity header is initialized by the wrapper. -/
def selected (decompress : Decompress) (verify : Verify) (wire : ByteArray) :
    Option CheckedRecord :=
  if wire.size > 300 then none
  else match referenceUsing (checkV4Using decompress verify) 10240 wire with
    | .checked r => some r
    | _ => none

def reference (decompress : Decompress) (verify : Verify) (table : NodeAdd.Table)
    (wire : ByteArray) : NodeAdd.Decision :=
  match selected decompress verify wire with
  | none => .omit
  | some r => if size : r.publicKey.size = 33 then NodeAdd.reference table (routed wire r size)
              else .omit

end Discv5.OnAddNode
