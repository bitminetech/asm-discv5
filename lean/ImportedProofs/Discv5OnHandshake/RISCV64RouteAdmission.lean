import ImportedProofs.Discv5OnHandshake.RouteRaw
import Proofs.Discv5OnAddNodeRISCV64Readback

noncomputable section

namespace Discv5.OnAddNode.Handshake.RISCV64
open Discv5.OnAddNode.RISCV64 (atBase field_view sequence_view decoded load64)

open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (enrBase decodedRecord recordData recordBase recordLength recordSize payloadBase payloadOffset)

variable {p : Placement} {s : Machine} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

theorem record_at (h : RecordAt (atBase (view p s) (recordBase s)) wire) (small : wire.size ≤ 300) :
    recordSize p s = 324 ∧ mappedBytes (view p s) (recordBase s + 8#64) 8 = 24#64 ∧
      recordLength p s = wire.size ∧ recordData p s = wire.data.toList := by
  have cap := (load64 (view p s) (recordBase s) 0).trans h.capacity
  rw [BitVec.add_zero] at cap
  have off := (load64 (view p s) (recordBase s) 8).trans h.offset
  have count := (load64 (view p s) (recordBase s) 16).trans h.count
  have len : recordLength p s = wire.size := by
    unfold recordLength
    rw [show mappedBytes (view p s) (recordBase s + 16#64) 8 = _ from count, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [recordSize, cap]; rfl, off, len, ?_⟩
  have data : payloadBase p s = recordBase s + 24#64 := by
    unfold payloadBase payloadOffset
    rw [show mappedBytes (view p s) (recordBase s + 8#64) 8 = _ from off]
  rw [recordData, len, data, ← h.recover]
  apply List.map_congr_left
  intro i _
  simp only [atBase, BitVec.ofNat_add, BitVec.add_assoc]

theorem node_input {dec : Decompress} {ver : Verify} (law : PointLaw dec)
    (ok : selected dec ver wire = some r)
    (h : RecordAt (atBase (view p s) (recordBase s)) wire)
    (output : Published (atBase (view p s) (enrBase s)) r) :
    Admission wire r (decodedRecord p s r.record) (mappedBytes (view p s) (enrBase s + 72#64) 8)
      (ENREndpoint.RISCV64.fields (view p s) (enrBase s)) := by
  have size := (authentication (selection.mp ok).2.2).keySize
  have bytes := (record_at h (valid_length ok).2).2.2.2
  rw [decoded output size bytes, sequence_view output, field_view output]
  exact admitted law ok size

end Discv5.OnAddNode.Handshake.RISCV64
