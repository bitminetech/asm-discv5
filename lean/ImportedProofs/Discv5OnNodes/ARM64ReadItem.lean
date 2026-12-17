import ImportedProofs.Discv5OnNodes.Canonical
import ImportedProofs.Discv5OnNodes.ARM64Evidence

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

open NodesRecord (Descriptor total)

variable {e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image}
  {f : NodesRecord.ARM64.Entry (visitLayout l i j x) t image}
  {ha hb : NodesRecord.ARM64.History (visitLayout l i j x)}
  {u w : State}

theorem request_at (entry : NodesRecord.ARM64.Entry (visitLayout l i j x) s image) :
    entry.request = sought (reader s) s.mem l i :=
  request_unique entry.init (record_views s)

/-- An oversized list is discarded before its payload address is read. -/
theorem descriptors (e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image) (f : NodesRecord.ARM64.Entry (visitLayout l i j x) t image)
    (publicOffset : ∀ d, e.item = some d → d.wire.size ≤ 300 →
      s.mem.read64 ((visitLayout l i j x).item.base+8#64) = t.mem.read64 ((visitLayout l i j x).item.base+8#64)) :
    e.item = f.item ∨
    ∃ d b, e.item = some d ∧ f.item = some b ∧
      300 < (total d.length).toNat ∧ d.length = b.length := by
  cases left : e.item with
  | none =>
    obtain ⟨raw,bytes⟩ := e.bytes left
    cases right : f.item with
    | none => exact .inl rfl
    | some b => exact False.elim (by have bad := bytes.symm.trans b.descriptor; cases bad)
  | some d =>
    cases right : f.item with
    | none =>
      obtain ⟨raw,bytes⟩ := f.bytes right
      have bad := bytes.symm.trans d.descriptor
      cases bad
    | some b =>
      have len := length_unique d b
      by_cases big : 300 < (total d.length).toNat
      · exact .inr ⟨d,b,rfl,rfl,big,len⟩
      have small : d.wire.size ≤ 300 := by
        rw [NodesRecord.Descriptor.wire,← d.size e.valid]
        exact Nat.le_of_not_gt big
      have other : b.wire.size ≤ 300 := by
        rw [NodesRecord.Descriptor.wire,← b.size f.valid,← len]
        exact Nat.le_of_not_gt big
      have first := ((e.list d left).load small).e.offset
      have second := ((f.list b right).load other).e.offset
      have eq := publicOffset d left small
      exact .inl (congrArg some (descriptor_unique e.valid d b
        (first.symm.trans (eq.trans second))))

theorem over_limit {d : Descriptor (visitLayout l i j x)} (hit : e.item = some d)
    (big : 300 < (total d.length).toNat) (run : NodesRecord.ARM64.Run e ha u) :
    ha = .large d := by
  have size : 300 < d.wire.size := by
    rw [NodesRecord.Descriptor.wire,← d.size e.valid]
    exact big
  cases run with
  | bytes miss => rw [hit] at miss; contradiction
  | large eq => rw [hit] at eq; cases eq; rfl
  | rejected eq small | checked eq small =>
    rw [hit] at eq
    cases eq
    exact False.elim (Nat.not_le.mpr size small)

end Discv5.OnNodes.ARM64
