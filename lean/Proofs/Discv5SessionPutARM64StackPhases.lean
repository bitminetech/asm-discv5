import Proofs.Discv5SessionPutARM64ParentStackTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 16384

theorem parent_phases_stack {base stop : Address} {s fa entered found w final u : State}
    {child middle prior : List Access} (policy : EntryPolicy base stop s)
    (pre : Replay base stop s (prologueEvents s base ++ argEvents base 0 8) fa)
    (branch : Replay base stop fa [observe fa (.bl (-236))] entered)
    (enteredSP : entered.sp = s.sp-96#64)
    (childEntry : Discv5.SessionFind.ARM64.Entry entered)
    (childDone : Discv5.SessionFind.ARM64.Completed entered found child)
    (childOutside : ¬Discv5.SessionFind.ARM64.CodeRegion entered stop)
    (main : PatchClassified base stop found middle w)
    (mainSafe : ∀ e ∈ middle, Nonpair e)
    (wSP : w.sp = s.sp-96#64)
    (last : PatchClassified base stop w (writeEvents base w) final)
    (finalSP : final.sp = s.sp) (atStop : final.pc = stop)
    (keyA : w.readReg64 (.gpr 21) ≠ w.sp) (keyB : w.readReg64 (.gpr 22) ≠ w.sp)
    (slotA : w.readReg64 (.gpr 23)+72#64 ≠ w.sp-96#64)
    (slotB : w.readReg64 (.gpr 23)+88#64 ≠ w.sp-96#64)
    (segment : Replay base stop s prior u) :
    u.sp = s.sp ∨ u.sp = s.sp-96#64 ∨ u.sp = (s.sp-96#64)-96#64 := by
  have childClass := checked_find_classified (base := base) childEntry childDone childOutside
  have whole := (((pre.append branch).append childClass.replay).append main.replay).append last.replay
  have total := replay_bounded_by_stop segment whole atStop
  let a := (prologueEvents s base ++ argEvents base 0 8).length
  let b := child.length
  let c := middle.length
  have wholeLen : ((prologueEvents s base ++ argEvents base 0 8) ++ [observe fa (.bl (-236))] ++ child ++ middle ++ writeEvents base w).length = a+1+b+c+(writeEvents base w).length := by
    simp [a,b,c,List.length_append,Nat.add_assoc]; omega
  by_cases early : prior.length ≤ a
  · exact (parent_prepare_prefix_stack policy segment early).elim Or.inl (fun h => Or.inr (Or.inl h))
  · have enoughA : a ≤ prior.length := by omega
    obtain ⟨x,pa,past⟩ := parent_replay_split segment a enoughA
    have faEq : x = fa := (replay_same_length pa pre (by simp only [List.length_take]; change min a prior.length = a; exact Nat.min_eq_left enoughA)).1
    subst x
    have afterA : 1 ≤ (prior.drop a).length := by simp [List.length_drop]; omega
    obtain ⟨y,pb,pastB⟩ := parent_replay_split past 1 afterA
    have enteredEq : y = entered := (replay_same_length pb branch (by simp only [List.length_take,List.length_cons,List.length_nil]; exact Nat.min_eq_left afterA)).1
    subst y
    by_cases inChild : ((prior.drop a).drop 1).length ≤ b
    · have h := parent_linked_find_prefix_stack childEntry childDone childOutside pastB (by simpa [b] using inChild)
      rcases h with h|h
      · exact Or.inr (Or.inl (h.trans enteredSP))
      · exact Or.inr (Or.inr (by rw [h,enteredSP]))
    · have enoughB : b ≤ ((prior.drop a).drop 1).length := by omega
      obtain ⟨z,pc,pastC⟩ := parent_replay_split pastB b enoughB
      have foundEq : z = found := (replay_same_length pc childClass.replay (by simp only [List.length_take]; change min b _ = b; exact Nat.min_eq_left enoughB)).1
      subst z
      have foundSP : found.sp = w.sp := (parent_nonpair_bounded_prefix main mainSafe main.replay (Nat.le_refl _)).symm
      by_cases inMain : (((prior.drop a).drop 1).drop b).length ≤ c
      · have same := parent_nonpair_bounded_prefix main mainSafe pastC (by simpa [c] using inMain)
        exact Or.inr (Or.inl (same.trans (foundSP.trans wSP)))
      · have enoughC : c ≤ (((prior.drop a).drop 1).drop b).length := by omega
        obtain ⟨v,pd,pastD⟩ := parent_replay_split pastC c enoughC
        have wEq : v = w := (replay_same_length pd main.replay (by simp only [List.length_take]; change min c _ = c; exact Nat.min_eq_left enoughC)).1
        subst v
        have remaining : ((((prior.drop a).drop 1).drop b).drop c).length ≤ (writeEvents base w).length := by
          rw [wholeLen] at total
          simp only [List.length_drop] at *
          omega
        have lastSP : final.sp = w.sp+96#64 := by rw [finalSP,wSP]; exact (BitVec.sub_add_cancel _ _).symm
        rcases parent_write_prefix_stack last lastSP keyA keyB slotA slotB pastD remaining with h|h
        · exact Or.inr (Or.inl (h.trans wSP))
        · exact Or.inl (by rw [h,wSP,BitVec.sub_add_cancel])
end Discv5.SessionPut.ARM64
