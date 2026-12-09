import Proofs.Discv5EntrySetRISCV64Compare
import Proofs.Discv5EntrySet

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def comparison (p : Placement) (initial : Machine) (i j : Nat) : Nat → Ordering
  | 0 => .eq
  | fuel + 1 =>
    let slotLen := ((view p initial).byteAt (slotAddress initial i)).toNat
    let keyLen := (keyLoan initial).size
    if slotLen ≤ j then (if slotLen = keyLen then .eq else .lt)
    else if keyLen ≤ j then .gt
    else
      let a := ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat
      let b := ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat
      if a < b then .lt else if b < a then .gt else comparison p initial i (j+1) fuel

def resultSite : Ordering → SiteIndex
  | .lt => 40
  | .gt => 45
  | .eq => 60

structure CompareExit (p : Placement) (initial : Machine) (base : Address) (i : Nat)
    (result : Ordering) (s : Machine) : Prop where
  cursor : Cursor p initial base (resultSite result) s
  index : s.regs.get? .x22 = some (BitVec.ofNat 64 i)
  length : s.regs.get? .x23 = some (mappedBytes (view p initial) (countAddress initial) 8)
  state : s.regs.get? .x9 = some (stateAddress initial)
  key : s.regs.get? .x18 = some (keyLoan initial).base
  keySize : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size)
  value : s.regs.get? .x20 = some (valueLoan initial).base
  valueSize : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)
  memory : s.mem = (spillMemory p initial 13).mem
  unchanged : ∀ a, Readable initial a → ¬(stack initial).Contains a →
    (view p s).byteAt a = (view p initial).byteAt a

private theorem exit_of_registers {p : Placement} {initial s t : Machine} {base : Address} {i j : Nat}
    (head : CompareHead p initial base i j s) (result : Ordering)
    (cursor : Cursor p initial base (resultSite result) t)
    (regs : ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x30 → r ≠ .x31 → t.regs.get? r = s.regs.get? r)
    (spill : t.mem = (spillMemory p initial 13).mem)
    (memory : ∀ a, Readable initial a → ¬(stack initial).Contains a →
      (view p t).byteAt a = (view p initial).byteAt a) : CompareExit p initial base i result t := by
  refine ⟨cursor,?_,?_,?_,?_,?_,?_,?_,spill,memory⟩
  all_goals first
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.index
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.length
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.state
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.key
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.keySize
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.value
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.valueSize

theorem compare_loop {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16) (bound : j ≤ (keyLoan initial).size) (fuel : Nat)
    (enough : (keyLoan initial).size - j < fuel) :
    ∃ trace t, Replay base (link initial) s trace t ∧
      CompareExit p initial base i (comparison p initial i j fuel) t := by
  induction fuel generalizing j s with
  | zero => omega
  | succ fuel ih =>
    simp only [comparison]
    by_cases slotEnd : ((view p initial).byteAt (slotAddress initial i)).toNat ≤ j
    · rw [if_pos slotEnd]
      by_cases same : ((view p initial).byteAt (slotAddress initial i)).toNat = (keyLoan initial).size
      · rw [if_pos same]
        obtain ⟨trace,t,run,c,regs,spill,mem⟩ := compare_slot_equal entry head slotEnd bound same
        exact ⟨trace,t,run,exit_of_registers head .eq c (fun r a b _ _ => regs r a b) spill mem⟩
      · rw [if_neg same]
        have less : ((view p initial).byteAt (slotAddress initial i)).toNat < (keyLoan initial).size := by omega
        obtain ⟨trace,t,run,c,regs,spill,mem⟩ := compare_slot_shorter entry head slotEnd bound less
        exact ⟨trace,t,run,exit_of_registers head .lt c (fun r a b _ _ => regs r a b) spill mem⟩
    · rw [if_neg slotEnd]
      have insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat := by omega
      by_cases keyEnd : (keyLoan initial).size ≤ j
      · rw [if_pos keyEnd]
        obtain ⟨trace,t,run,c,regs,spill,mem⟩ := compare_key_end entry head insideSlot (by omega)
        exact ⟨trace,t,run,exit_of_registers head .gt c (fun r a b _ _ => regs r a b) spill mem⟩
      · rw [if_neg keyEnd]
        have insideKey : j < (keyLoan initial).size := by omega
        by_cases leftLess : ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat <
            ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat
        · rw [if_pos leftLess]
          obtain ⟨trace,t,run,c,regs,spill,mem⟩ := compare_slot_less entry head indexBound insideSlot insideKey leftLess
          exact ⟨trace,t,run,exit_of_registers head .lt c regs spill mem⟩
        · rw [if_neg leftLess]
          by_cases rightLess : ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat <
              ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat
          · rw [if_pos rightLess]
            obtain ⟨trace,t,run,c,regs,spill,mem⟩ := compare_key_less entry head indexBound insideSlot insideKey rightLess
            exact ⟨trace,t,run,exit_of_registers head .gt c regs spill mem⟩
          · rw [if_neg rightLess]
            have same : (view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j) =
                (view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j) :=
              BitVec.eq_of_toNat_eq (by omega)
            obtain ⟨first,u,run,next⟩ := compare_equal_step entry head indexBound insideSlot insideKey same
            obtain ⟨rest,t,follow,exit⟩ := ih next (by omega) (by omega)
            exact ⟨first ++ rest,t,run.append follow,exit⟩


/-- The executable byte comparisons implement the reference lexicographic scan. -/
theorem comparison_reference {p : Placement} {initial : Machine} {i j fuel : Nat}
    (left right : List UInt8)
    (leftLength : left.length = ((view p initial).byteAt (slotAddress initial i)).toNat)
    (rightLength : right.length = (keyLoan initial).size)
    (leftByte : ∀ k (h : k < left.length), left[k].toBitVec =
      (view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k))
    (rightByte : ∀ k (h : k < right.length), right[k].toBitVec =
      (view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k))
    (leftBound : j ≤ left.length) (rightBound : j ≤ right.length)
    (enough : right.length - j < fuel) :
    comparison p initial i j fuel = keyScan (left.drop j) (right.drop j) := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
    simp only [comparison, ← leftLength, ← rightLength]
    by_cases leftEnd : left.length ≤ j
    · rw [if_pos leftEnd]
      have leftNil : left.drop j = [] := List.drop_eq_nil_iff.mpr leftEnd
      rw [leftNil]
      by_cases same : left.length = right.length
      · rw [if_pos same, List.drop_eq_nil_iff.mpr (by omega : right.length ≤ j)]
        rfl
      · rw [if_neg same, List.drop_eq_getElem_cons (show j < right.length by omega)]
        rfl
    · rw [if_neg leftEnd]
      have l : j < left.length := by omega
      by_cases rightEnd : right.length ≤ j
      · rw [if_pos rightEnd, List.drop_eq_getElem_cons l, List.drop_eq_nil_iff.mpr rightEnd]
        rfl
      · rw [if_neg rightEnd]
        have r : j < right.length := by omega
        rw [List.drop_eq_getElem_cons l, List.drop_eq_getElem_cons r, keyScan]
        have lNat : left[j].toNat = ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat := by
          simpa using congrArg BitVec.toNat (leftByte j l)
        have rNat : right[j].toNat = ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat := by
          simpa using congrArg BitVec.toNat (rightByte j r)
        simp only [UInt8.lt_iff_toNat_lt, lNat, rNat]
        split <;> first | rfl | skip
        split <;> first | rfl | skip
        exact ih (by omega) (by omega) (by omega)


/-- A scan probe returns the ordering of the actual two reference keys. -/
theorem compare_slot {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (head : ScanHead p initial base i s)
    (inside : i < count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧
      CompareExit p initial base i (keyScan (readSlot p initial initial i).key (input p initial).key) t := by
  have bound : i < 16 := by have h := entry.countBound; simp [capacity] at h; omega
  obtain ⟨first,u,run,probe⟩ := prepare_probe entry head inside
  obtain ⟨middle,v,follow,ready⟩ := compare_start entry probe bound
  let left := (readSlot p initial initial i).key
  let right := (input p initial).key
  have leftLength : left.length = ((view p initial).byteAt (slotAddress initial i)).toNat := by
    simp [left,readSlot,bytes,slotByte]
  have rightLength : right.length = (keyLoan initial).size := by simp [right,input,bytes]
  have leftByte (k : Nat) (fit : k < left.length) : left[k].toBitVec =
      (view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) := by
    simp [left,readSlot,bytes,keyOffset]
  have rightByte (k : Nat) (fit : k < right.length) : right[k].toBitVec =
      (view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k) := by
    simp [right,input,bytes]
  let fuel := (keyLoan initial).size + 1
  obtain ⟨last,t,finish,exit⟩ := compare_loop entry ready bound (by omega) fuel (by simp [fuel])
  have correct := comparison_reference (i := i) (j := 0) (fuel := fuel) left right leftLength rightLength
    leftByte rightByte (by omega) (by omega) (by simp [fuel,rightLength])
  simp only [List.drop_zero] at correct
  rw [correct] at exit
  exact ⟨_,t,(run.append follow).append finish,exit⟩

end Discv5.EntrySet.RISCV64
