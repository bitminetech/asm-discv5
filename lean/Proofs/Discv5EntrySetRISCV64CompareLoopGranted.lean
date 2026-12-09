import Proofs.Discv5EntrySetRISCV64CompareLoop
import Proofs.Discv5EntrySetRISCV64CompareGranted
import Proofs.Discv5EntrySet

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem granted_exit_of_registers {p : Placement} {initial s t : Machine} {base : Address} {i j : Nat}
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

theorem granted_compare_loop {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16) (bound : j ≤ (keyLoan initial).size) (fuel : Nat)
    (enough : (keyLoan initial).size - j < fuel) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length ≤ 10 * fuel ∧ DataGrants p initial trace ∧
      CompareExit p initial base i (comparison p initial i j fuel) t := by
  induction fuel generalizing j s with
  | zero => omega
  | succ fuel ih =>
    simp only [comparison]
    by_cases slotEnd : ((view p initial).byteAt (slotAddress initial i)).toNat ≤ j
    · rw [if_pos slotEnd]
      by_cases same : ((view p initial).byteAt (slotAddress initial i)).toNat = (keyLoan initial).size
      · rw [if_pos same]
        obtain ⟨trace,t,run,len,grants,c,regs,spill,mem⟩ := granted_compare_slot_equal entry head slotEnd bound same
        exact ⟨trace,t,run,by omega,grants,granted_exit_of_registers head .eq c (fun r a b _ _ => regs r a b) spill mem⟩
      · rw [if_neg same]
        have less : ((view p initial).byteAt (slotAddress initial i)).toNat < (keyLoan initial).size := by omega
        obtain ⟨trace,t,run,len,grants,c,regs,spill,mem⟩ := granted_compare_slot_shorter entry head slotEnd bound less
        exact ⟨trace,t,run,by omega,grants,granted_exit_of_registers head .lt c (fun r a b _ _ => regs r a b) spill mem⟩
    · rw [if_neg slotEnd]
      have insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat := by omega
      by_cases keyEnd : (keyLoan initial).size ≤ j
      · rw [if_pos keyEnd]
        obtain ⟨trace,t,run,len,grants,c,regs,spill,mem⟩ := granted_compare_key_end entry head insideSlot (by omega)
        exact ⟨trace,t,run,by omega,grants,granted_exit_of_registers head .gt c (fun r a b _ _ => regs r a b) spill mem⟩
      · rw [if_neg keyEnd]
        have insideKey : j < (keyLoan initial).size := by omega
        by_cases leftLess : ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat <
            ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat
        · rw [if_pos leftLess]
          obtain ⟨trace,t,run,len,grants,c,regs,spill,mem⟩ := granted_compare_slot_less entry head indexBound insideSlot insideKey leftLess
          exact ⟨trace,t,run,by omega,grants,granted_exit_of_registers head .lt c regs spill mem⟩
        · rw [if_neg leftLess]
          by_cases rightLess : ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat <
              ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat
          · rw [if_pos rightLess]
            obtain ⟨trace,t,run,len,grants,c,regs,spill,mem⟩ := granted_compare_key_less entry head indexBound insideSlot insideKey rightLess
            exact ⟨trace,t,run,by omega,grants,granted_exit_of_registers head .gt c regs spill mem⟩
          · rw [if_neg rightLess]
            have same : (view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j) =
                (view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j) :=
              BitVec.eq_of_toNat_eq (by omega)
            obtain ⟨first,u,run,len,grantFirst,next⟩ := granted_compare_equal_step entry head indexBound insideSlot insideKey same
            obtain ⟨rest,t,follow,restLen,grantRest,exit⟩ := ih next (by omega) (by omega)
            exact ⟨first ++ rest,t,run.append follow,by simp only [List.length_append]; omega,by intro e member; rcases List.mem_append.mp member with a | b; exact grantFirst e a; exact grantRest e b,exit⟩



end Discv5.EntrySet.RISCV64
