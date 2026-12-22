import ImportedProofs.Secp256k1Sign.StepMinimum

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

def packetOK (size len family : Word) : Bool :=
  if 1280 < len then false else if size + (-56) < len then false
  else if family = 4 then true else decide (family = 6)

def nodeOK (size len : Word) : Bool :=
  if size + (-24) < len then false else true

def endpointOK (family port : Word) : Bool :=
  if family ≠ 4 ∧ family ≠ 6 then false else if 65536 ≤ port then false else true

def entryResult (a size len value : Word) : Probe :=
  if len = 0 then .localResult false else
  if 16 < len then .localResult false else
  if 64 < value then .localResult false else
  if size + (-48) < value then .localResult false else .owned (a+24) len.toNat

theorem available (size header : Word) (fits : header.toNat ≤ size.toNat) :
    (size + -header).toNat = size.toNat - header.toNat := by
  rw [← BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le (BitVec.le_def.mpr fits)]

variable (load : Word → Word) (atEvent size : Word)

theorem packet_fields (fits : 56 ≤ size.toNat) :
    Tag.datagram.fields load atEvent size.toNat =
      .localResult (packetOK size (load (atEvent+48)) (load (atEvent+24))) := by
  have room : (size + (-56)).toNat = size.toNat - 56 := available size 56 fits
  simp only [Tag.fields,familyAt,packetOK,BitVec.lt_def,room]
  apply congrArg Probe.localResult
  apply Bool.eq_iff_iff.mpr
  simp [and_assoc]

theorem node_fields (fits : 24 ≤ size.toNat) :
    Tag.addNode.fields load atEvent size.toNat =
      .localResult (nodeOK size (load (atEvent+16))) := by
  have room : (size + (-24)).toNat = size.toNat - 24 := available size 24 fits
  simp only [Tag.fields,nodeOK,BitVec.lt_def,room]
  apply congrArg Probe.localResult
  apply Bool.eq_iff_iff.mpr
  simp

theorem endpoint_fields :
    Tag.endpoint.fields load atEvent size.toNat =
      .localResult (endpointOK (load (atEvent+24)) (load (atEvent+16))) := by
  simp only [Tag.fields,familyAt,endpointOK,BitVec.le_def]
  apply congrArg Probe.localResult
  apply Bool.eq_iff_iff.mpr
  simp

theorem entry_fields (fits : 48 ≤ size.toNat) :
    Tag.entry.fields load atEvent size.toNat =
      entryResult atEvent size (load (atEvent+16)) (load (atEvent+40)) := by
  have room : (size + (-48)).toNat = size.toNat - 48 := available size 48 fits
  have zero (x : Word) : x.toNat = 0 ↔ x = 0 := by bv_omega
  simp only [Tag.fields,inspectEntry,if_neg (Nat.not_lt.mpr fits),entryResult,
    BitVec.lt_def,room,zero,show (16 : Word).toNat = 16 by rfl,
    show (64 : Word).toNat = 64 by rfl]
  rw [ite_or,ite_or]

end Discv5.Step
