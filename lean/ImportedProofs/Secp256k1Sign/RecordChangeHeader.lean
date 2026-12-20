import ImportedProofs.Secp256k1Sign.RecordChangeEvent

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)

def Request.header : Request → Address × Address
  | .entry _ => (0, 0)
  | .ipv4 _ port => (4, BitVec.ofNat 64 port.toNat)
  | .ipv6 _ port => (6, BitVec.ofNat 64 port.toNat)

theorem EndpointFields.header {read : ReadByte} {a family port : Address} {req : Request}
    (fields : EndpointFields read a family port req) :
    (family, port) = req.header := by
  have size : (UInt16.ofNat port.toNat).toNat = port.toNat % 65536 := rfl
  cases fields with
  | ipv4 tag fits | ipv6 tag fits =>
    rw [tag,Request.header,size,Nat.mod_eq_of_lt fits,BitVec.ofNat_toNat]
    rfl

end Discv5.RecordBuild.Change
