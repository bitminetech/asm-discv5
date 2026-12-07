import Proofs.Discv5OwnedKeyRISCV64Run

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem same_length {p q : Placement} {s t : Machine} (pin : PublicEq p q s t) (i : Candidate) :
    sameLength s i = sameLength t i := by unfold sameLength; rw [pin.length]

private theorem hit_public {p q : Placement} {s t : Machine} (pin : PublicEq p q s t) (i : Candidate) :
    hit p s i = hit q t i := by
  rw [hit_check, hit_check, ← same_length pin i]
  cases lengths : sameLength s i
  · rfl
  · have same : keyLength s = BitVec.ofNat 64 (count i) := beq_iff_eq.mp lengths
    have compared : Discv5.Reference.byteEqual (keyByte p s) (fun k => (tableKey i)[k]!) (count i) =
        Discv5.Reference.byteEqual (keyByte q t) (fun k => (tableKey i)[k]!) (count i) := by
      apply congrArg (fun bit : Bool => if bit then 1 else 0)
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      apply forall_congr'
      intro k
      apply imp_congr_right
      intro within
      have loan : k < (input s).size := input_size same ▸ List.mem_range.mp within
      simp only [pin.bytes _ loan]
    rw [compared]

private theorem probe_public {p q : Placement} {s t : Machine} {base : Address}
    (pin : PublicEq p q s t) (i : Candidate) : probeTrace s base i = probeTrace t base i := by
  unfold probeTrace
  rw [same_length pin, pin.key]

private theorem scan_public {p q : Placement} {s t : Machine} {base : Address}
    (pin : PublicEq p q s t) (index remaining : Nat) :
    scanTrace p s base index remaining = scanTrace q t base index remaining := by
  induction remaining generalizing index with
  | zero => rfl
  | succ n ih =>
    unfold scanTrace
    rw [probe_public pin, hit_public pin, ih]

private theorem scan_hit_public {p q : Placement} {s t : Machine}
    (pin : PublicEq p q s t) (index remaining : Nat) :
    scanHit p s index remaining = scanHit q t index remaining := by
  induction remaining generalizing index with
  | zero => rfl
  | succ n ih =>
    unfold scanHit
    rw [hit_public pin, ih]

theorem public_result {p q : Placement} {s t : Machine} (pin : PublicEq p q s t) : result p s = result q t := by
  rw [result_scan, result_scan, scan_hit_public pin]

private theorem spill_public {p q : Placement} {s t : Machine} (pin : PublicEq p q s t) (n : Nat) :
    spillSlot s n = spillSlot t n := by
  change (stackPointer s - 112#64) + BitVec.ofNat 64 (8 * n) =
    (stackPointer t - 112#64) + BitVec.ofNat 64 (8 * n)
  rw [pin.stack]

private theorem spills_public {p q : Placement} {s t : Machine} {base : Address}
    (pin : PublicEq p q s t) (n : Nat) (fits : n ≤ 13) : spillsTrace s base n fits = spillsTrace t base n fits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spillsTrace
    rw [ih (by omega), spill_public pin]

theorem public_trace {p q : Placement} {s t : Machine} (pin : PublicEq p q s t) (base : Address) :
    fullTrace p s base = fullTrace q t base := by
  unfold fullTrace prepareTrace exitTrace restoreTrace
  rw [spills_public pin, scan_public pin]
  congr 2
  apply List.map_congr_left
  intro n _
  rw [spill_public pin]

theorem peer_public {p : Placement} {s : Machine} {base : Address} {other : Machine}
    (entry : Entry p s base) (stable : StableLoan p s other base)
    (sameRegs : other.regs = s.regs) : PublicEq p p s other := by
  have kp : key s = key other := by unfold key; rw [sameRegs]
  refine ⟨by unfold stackPointer; rw [sameRegs], by unfold link; rw [sameRegs],
    kp, by unfold keyLength; rw [sameRegs], ?_⟩
  intro i hi
  unfold keyByte
  rw [← kp]
  exact (stable.2 _ (.inr (.inl (.inl (region_contains_offset _ entry.inputValid i hi))))).symm

end Discv5.OwnedKey.RISCV64
