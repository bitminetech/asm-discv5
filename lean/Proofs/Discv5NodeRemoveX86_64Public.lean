import Proofs.Discv5NodeRemoveX86_64Boundary

namespace Discv5.Requirements.NodeRemove.X86_64
open X86 Discv5.Baseline Discv5.Model.NodeRemove.X86_64
open Discv5.Reference.NodeCount (Slot slotSize slotAddress slots)
open Discv5.Model.NodeRemove.ARM64 (byteDistinct)
open Discv5.Reference.NodeRemove (promoted scan scan_congr scan_index qualifies stores promoteStores)

theorem sameIndex {a b : Cpu} (same : PublicEq a b) : nodeIndex a = nodeIndex b := by
  unfold nodeIndex
  rw [same.2.2.1, same.2.2.2.1]

theorem sameMarker {leftAuth rightAuth : Authority} {a b : Cpu} (left : Entry leftAuth a) (right : Entry rightAuth b) (same : PublicEq a b) :
    initialMarker a = initialMarker b := by
  rw [initialMarker_eq left.call, initialMarker_eq right.call, ← sameIndex same]
  exact congrArg Slot.marker (same.2.2.2.2.2.2 _ left.call.inside)

theorem sameBucket {leftAuth rightAuth : Authority} {a b : Cpu} (left : Entry leftAuth a) (right : Entry rightAuth b) (same : PublicEq a b) :
    initialBucket a = initialBucket b := by
  rw [initialBucket_eq left.call, initialBucket_eq right.call, ← sameIndex same]
  exact congrArg Slot.bucket (same.2.2.2.2.2.2 _ left.call.inside)

theorem samePromotion {leftAuth : Authority} {a b : Cpu} (left : Entry leftAuth a) (same : PublicEq a b) :
    promoted (inputData a) (nodeIndex a) = promoted (inputData b) (nodeIndex b) := by
  rw [← sameIndex same]
  unfold promoted
  have compared := same.2.2.2.2.2.2
  dsimp only
  rw [compared _ left.call.inside]
  split
  · exact scan_congr (fun j h => congrArg (qualifies _) (compared j h))
      (fun j h => congrArg Slot.added (compared j h))
  · rfl

theorem clear_marker (s : Cpu) (j : Nat) :
    (slotAt (clear s) (tableBase s) j).marker =
      (if slotAddress (tableBase s) j + 104#64 = removed s + 104#64 then 0 else (inputData s j).marker) := by
  change (s.mem.write (removed s + 104#64) 0).read (slotAddress (tableBase s) j + 104#64) = _
  split
  · rename_i same
    rw [same]
    apply Mem.read_write_same
  · exact Mem.read_write_ne s.mem _ _ 0 (by assumption)

theorem clear_bucket {s : Cpu} {i j : Nat} (entry : CallEntry s i) (inside : j < slots) :
    (slotAt (clear s) (tableBase s) j).bucket = (inputData s j).bucket := by
  change (s.mem.write (removed s + 104#64) 0).read (slotAddress (tableBase s) j + 105#64) = _
  apply Mem.read_write_ne
  rw [entry.selected]
  exact byteDistinct entry.tableValid inside entry.inside (by decide) (by decide) (by decide)

theorem clear_age {s : Cpu} {i j : Nat} (entry : CallEntry s i) (inside : j < slots) :
    (slotAt (clear s) (tableBase s) j).added = (inputData s j).added := by
  change (s.mem.write (removed s + 104#64) 0).readSize .q (slotAddress (tableBase s) j + 120#64) = _
  apply readWord_writeByte_outside
  intro k hk
  rw [entry.selected, BitVec.add_assoc, show 120#64 = BitVec.ofNat 64 120 from rfl, ← BitVec.ofNat_add]
  exact byteDistinct entry.tableValid inside entry.inside (by unfold slotSize; omega) (by decide) (by omega)

theorem sameAfterClear {leftAuth rightAuth : Authority} {a b : Cpu} (left : Entry leftAuth a) (right : Entry rightAuth b) (same : PublicEq a b)
    (j : Nat) (inside : j < slots) :
    slotAt (clear a) (tableBase a) j = slotAt (clear b) (tableBase b) j := by
  have data := same.2.2.2.2.2.2 j inside
  have marker : (slotAt (clear a) (tableBase a) j).marker =
      (slotAt (clear b) (tableBase b) j).marker := by
    rw [clear_marker a, clear_marker b, same.2.2.1, same.2.2.2.1, data]
  have bucket := (clear_bucket left.call inside).trans
    ((congrArg Slot.bucket data).trans (clear_bucket right.call inside).symm)
  have age := (clear_age left.call inside).trans
    ((congrArg Slot.added data).trans (clear_age right.call inside).symm)
  cases ha : slotAt (clear a) (tableBase a) j
  cases hb : slotAt (clear b) (tableBase b) j
  rw [ha, hb] at marker bucket age
  rw [Slot.mk.injEq]
  exact ⟨marker, bucket, age⟩

theorem expectedTrace_agrees {leftAuth rightAuth : Authority} {a b : Cpu} (left : Entry leftAuth a) (right : Entry rightAuth b)
    (same : PublicEq a b) : expectedTrace a (nodeIndex a) = expectedTrace b (nodeIndex b) := by
  have base := same.1
  have context := same.2.1
  have pointer := same.2.2.1
  have table := same.2.2.2.1
  have stack := same.2.2.2.2.2.1
  have mark := sameMarker left right same
  have bucket := sameBucket left right same
  have promote := samePromotion left same
  have header : prefixTrace a.rip a = prefixTrace b.rip b := by
    unfold prefixTrace
    rw [base, pointer]
  have start : scanStartTrace a.rip a = scanStartTrace b.rip b := by
    unfold scanStartTrace
    rw [base, context]
  have body : scanTrace a.rip (tableBase a) (slotAt (clear a) (tableBase a)) (initialBucket a) 0 slots =
      scanTrace b.rip (tableBase b) (slotAt (clear b) (tableBase b)) (initialBucket b) 0 slots := by
    suffices h : scanTrace a.rip (tableBase a) (slotAt (clear a) (tableBase a)) (initialBucket a) 0 slots =
        scanTrace a.rip (tableBase a) (slotAt (clear b) (tableBase b)) (initialBucket a) 0 slots by
      rw [h, base, table, bucket]
    exact scanTrace_congr 0 slots (by simp) (sameAfterClear left right same)
  unfold expectedTrace
  rw [header, mark, start, body, promote, base, context, table, stack]

theorem traces_agree {leftAuth rightAuth : Authority} {a b af bf : Cpu} {x y : List Observation}
    (left : Entry leftAuth a) (right : Entry rightAuth b) (same : PublicEq a b)
    (first : Completed a af x) (second : Completed b bf y) : x = y := by
  rw [(post left first).1, (post right second).1, expectedTrace_agrees left right same]

theorem writes_agree {leftAuth : Authority} {a b : Cpu} (left : Entry leftAuth a) (same : LeaseAgreement a b) :
    referenceWrites a = referenceWrites b := by
  have choice := samePromotion left same.1
  have idx := sameIndex same.1
  have table := same.1.2.2.2.1
  unfold referenceWrites stores
  rw [choice, idx, table, same.2]

end Discv5.Requirements.NodeRemove.X86_64
