import ImportedProofs.Discv5OnHandshake.RouteRaw
import Proofs.Discv5OnAddNodeX86_64Readback

namespace Discv5.OnAddNode.Handshake.X86_64
open Discv5.OnAddNode.X86_64 (atBase field_view sequence_view decoded load64)

open X86
open Discv5.NodeAdd.X86_64 (enrBase decodedRecord recordData recordBase recordLength recordSize payloadBase)

private theorem payload_map (m : Mem) (a : BitVec 64) (n : Nat) :
    Discv5.Copy.X86_64.readBytes m a n = (List.range n).map (atBase m a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Discv5.Copy.X86_64.readBytes, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, atBase, BitVec.add_zero,
      List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, atBase, BitVec.add_assoc, Nat.succ_eq_add_one, Nat.add_comm i 1,
      BitVec.ofNat_add]
    rfl

variable {s : Cpu} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

theorem record_at (h : RecordAt (atBase s.mem (recordBase s)) wire) (small : wire.size ≤ 300) :
    recordSize s = 324 ∧ s.mem.readSize .q (recordBase s + 8#64) = 24#64 ∧
      recordLength s = wire.size ∧ recordData s = wire.data.toList := by
  have cap := (load64 s.mem (recordBase s) 0).trans h.capacity
  rw [BitVec.add_zero] at cap
  have off := (load64 s.mem (recordBase s) 8).trans h.offset
  have count := (load64 s.mem (recordBase s) 16).trans h.count
  have len : recordLength s = wire.size := by
    unfold recordLength
    rw [show s.mem.readSize .q (recordBase s + 16#64) = _ from count, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [recordSize, cap]; rfl, off, len, ?_⟩
  have data : payloadBase s = recordBase s + 24#64 := by
    unfold payloadBase
    rw [show s.mem.readSize .q (recordBase s + 8#64) = _ from off]
  rw [recordData, len, data, payload_map, List.map_map, ← h.recover]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, atBase, BitVec.ofNat_add, BitVec.add_assoc]

theorem node_input {dec : Decompress} {ver : Verify} (law : PointLaw dec)
    (ok : selected dec ver wire = some r)
    (h : RecordAt (atBase s.mem (recordBase s)) wire)
    (output : Published (atBase s.mem (enrBase s)) r) :
    Admission wire r (decodedRecord s r.record) (s.mem.readSize .q (enrBase s + 72#64))
      (ENREndpoint.X86_64.fields s.mem (enrBase s)) := by
  have size := (authentication (selection.mp ok).2.2).keySize
  have bytes := (record_at h (valid_length ok).2).2.2.2
  rw [decoded output size bytes, sequence_view output, field_view output]
  exact admitted law ok size

end Discv5.OnAddNode.Handshake.X86_64
