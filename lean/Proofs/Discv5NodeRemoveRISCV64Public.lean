import Proofs.Discv5NodeRemoveRISCV64Access

namespace Discv5.Requirements.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.NodeRemove.RISCV64
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Reference.NodeCount (Slot slotSize slotAddress slots)
open Discv5.Reference.NodeRemove (promoted scan scan_congr qualifies stores)
open Discv5.Model.NodeRemove.ARM64 (slotInside byteDistinct)

theorem sameIndex {p q : Placement} {a b : Machine} (same : PublicEq p q a b) :
    nodeIndex p a = nodeIndex q b := by
  unfold nodeIndex
  rw [same.2.2.1, same.2.2.2.1]

theorem sameMarker {p q : Placement} {a b : Machine} (left : Entry p a) (right : Entry q b)
    (same : PublicEq p q a b) : initialMarker p a = initialMarker q b := by
  rw [initialMarker_eq left.call, initialMarker_eq right.call, ← sameIndex same]
  exact congrArg Slot.marker (same.2.2.2.2.2 _ left.call.inside)

theorem sameBucket {p q : Placement} {a b : Machine} (left : Entry p a) (right : Entry q b)
    (same : PublicEq p q a b) : initialBucket p a = initialBucket q b := by
  rw [initialBucket_eq left.call, initialBucket_eq right.call, ← sameIndex same]
  exact congrArg Slot.bucket (same.2.2.2.2.2 _ left.call.inside)

theorem samePromotion {p q : Placement} {a b : Machine} (left : Entry p a) (same : PublicEq p q a b) :
    promoted (inputData p a) (nodeIndex p a) = promoted (inputData q b) (nodeIndex q b) := by
  rw [← sameIndex same]
  unfold promoted
  dsimp only
  have compared := same.2.2.2.2.2
  rw [compared _ left.call.inside]
  split
  · exact scan_congr (fun j h => congrArg (qualifies _) (compared j h))
      (fun j h => congrArg Slot.added (compared j h))
  · rfl

theorem clear_other {place : Placement} {s : Machine} {i : Nat} (entry : CallEntry place s i)
    (read : Address) (inside : (tableRegion place s).Contains read) (apart : read ≠ removed s + 104#64) :
    (place.mapping (clear place s)).byteAt read = (place.mapping s).byteAt read := by
  have write : (tableRegion place s).Contains (removed s + 104#64) := by
    rw [entry.selected]
    exact slotInside entry.tableValid entry.inside (by decide)
  exact patch_byte_other place s _ _ _ (fun eq => apart (entry.env.platform.writeInjective _ _ inside write eq))

theorem clear_marker {place : Placement} {s : Machine} {i j : Nat} (entry : CallEntry place s i)
    (inside : j < slots) :
    let address := slotAddress (tableBase (place.mapping s) s) j + 104#64
    (slotAt (place.mapping (clear place s)) (tableBase (place.mapping s) s) j).marker =
      (if address = removed s + 104#64 then 0 else (inputData place s j).marker) := by
  dsimp only
  let address := slotAddress (tableBase (place.mapping s) s) j + 104#64
  change (place.mapping (clear place s)).byteAt address =
    (if address = removed s + 104#64 then 0 else (place.mapping s).byteAt address)
  split
  · rename_i eq
    rw [eq, clear]
    exact patch_byte_same place s _ 0
  · exact clear_other entry address (slotInside entry.tableValid inside (by decide)) (by assumption)

theorem clear_bucket {place : Placement} {s : Machine} {i j : Nat} (entry : CallEntry place s i)
    (inside : j < slots) :
    (slotAt (place.mapping (clear place s)) (tableBase (place.mapping s) s) j).bucket =
      (inputData place s j).bucket := by
  apply clear_other entry _ (slotInside entry.tableValid inside (k := 105) (by decide))
  rw [entry.selected]
  exact byteDistinct entry.tableValid inside entry.inside (by decide) (by decide) (by decide)

theorem clear_age {place : Placement} {s : Machine} {i j : Nat} (entry : CallEntry place s i)
    (inside : j < slots) :
    (slotAt (place.mapping (clear place s)) (tableBase (place.mapping s) s) j).added =
      (inputData place s j).added := by
  apply mappedBytes_congr_at
  intro k hk
  apply clear_other entry _ (tableByte entry inside (off := 120) (by unfold slotSize; omega))
  rw [entry.selected, address_offset (slotAddress (tableBase (place.mapping s) s) j) 120 k]
  exact byteDistinct entry.tableValid inside entry.inside (by unfold slotSize; omega) (by decide) (by omega)

theorem sameAfterClear {p q : Placement} {a b : Machine} (left : Entry p a) (right : Entry q b)
    (same : PublicEq p q a b) (j : Nat) (inside : j < slots) :
    slotAt (p.mapping (clear p a)) (tableBase (p.mapping a) a) j =
      slotAt (q.mapping (clear q b)) (tableBase (q.mapping b) b) j := by
  let x := slotAt (p.mapping (clear p a)) (tableBase (p.mapping a) a) j
  let y := slotAt (q.mapping (clear q b)) (tableBase (q.mapping b) b) j
  change x = y
  have data := same.2.2.2.2.2 j inside
  have marker : x.marker = y.marker := by
    dsimp only [x, y]
    rw [clear_marker left.call inside, clear_marker right.call inside]
    rw [same.2.2.1, same.2.2.2.1, data]
  have bucket := (clear_bucket left.call inside).trans
    ((congrArg Slot.bucket data).trans (clear_bucket right.call inside).symm)
  have age := (clear_age left.call inside).trans ((congrArg Slot.added data).trans (clear_age right.call inside).symm)
  change x.bucket = y.bucket at bucket
  change x.added = y.added at age
  cases ha : x
  cases hb : y
  rw [ha, hb] at marker bucket age
  rw [Slot.mk.injEq]
  exact ⟨marker, bucket, age⟩

theorem expectedTrace_agrees {p q : Placement} {a b : Machine} (left : Entry p a) (right : Entry q b)
    (same : PublicEq p q a b) : expectedTrace p a (nodeIndex p a) = expectedTrace q b (nodeIndex q b) := by
  have base := same.1
  have context := same.2.1
  have pointer := same.2.2.1
  have table := same.2.2.2.1
  have mark := sameMarker left right same
  have bucket := sameBucket left right same
  have promote := samePromotion left same
  have header : prefixTrace a = prefixTrace b := by
    unfold prefixTrace
    rw [base, pointer]
  have body : scanTrace (pc a) (tableBase (p.mapping a) a)
        (slotAt (p.mapping (clear p a)) (tableBase (p.mapping a) a)) (initialBucket p a) 0 slots =
      scanTrace (pc b) (tableBase (q.mapping b) b)
        (slotAt (q.mapping (clear q b)) (tableBase (q.mapping b) b)) (initialBucket q b) 0 slots := by
    suffices h : scanTrace (pc a) (tableBase (p.mapping a) a)
        (slotAt (p.mapping (clear p a)) (tableBase (p.mapping a) a)) (initialBucket p a) 0 slots =
      scanTrace (pc a) (tableBase (p.mapping a) a)
        (slotAt (q.mapping (clear q b)) (tableBase (q.mapping b) b)) (initialBucket p a) 0 slots by
      rw [h, base, table, bucket]
    exact scanTrace_congr 0 slots (by simp) (sameAfterClear left right same)
  unfold expectedTrace
  dsimp only
  rw [header, mark, body, promote, base, context, table]

theorem traces_agree {p q : Placement} {a b af bf : Machine} {x y : List Observation}
    (left : Entry p a) (right : Entry q b) (same : PublicEq p q a b)
    (first : Completed a af x) (second : Completed b bf y) : x = y := by
  rw [(post left first).1, (post right second).1, expectedTrace_agrees left right same]

theorem writes_agree {p q : Placement} {a b : Machine} (left : Entry p a)
    (same : LeaseAgreement p q a b) : referenceWrites p a = referenceWrites q b := by
  have choice := samePromotion left same.1
  have idx := sameIndex same.1
  have table := same.1.2.2.2.1
  unfold referenceWrites stores
  rw [choice, idx, table, same.2]

end Discv5.Requirements.NodeRemove.RISCV64
