import Proofs.Discv5EntrySetX86_64ReplaceCount

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

theorem every_run_count {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (done : Completed s t events) :
    t.mem.readSize .q (countAddress s) = BitVec.ofNat 64 (update (oldEntries s) (input s)).2.length := by
  by_cases same : (scan (input s).key (oldEntries s)).2 = true
  · exact replacement_count entry same done
  · have newKey : (scan (input s).key (oldEntries s)).2 = false := Bool.eq_false_iff.mpr same
    by_cases room : count s < capacity
    · obtain ⟨u,other,complete,_,_,_,_,counted⟩ := insert_run entry _root_.X86_64.discv5_copy.equal newKey room
      obtain ⟨rfl,_⟩ := completed_unique entry done complete
      rw [counted]
      have outcome := outcome_native s
      rw [newKey] at outcome
      simp only [Bool.false_eq_true,if_false,if_pos room] at outcome
      unfold update
      rw [outcome]
      simp only [List.length_append,List.length_take,List.length_cons,List.length_drop]
      have length : (oldEntries s).length = count s := by simp [oldEntries,entries]
      have selectedLimit := selected_bound s
      rw [length,Nat.min_eq_left (selected_bound s)]
      congr 1
      omega
    · have full : count s = capacity := by have bound := entry.countBound; omega
      obtain ⟨u,complete,_,_,_,outside⟩ := full_run entry full newKey
      obtain ⟨rfl,_⟩ := completed_unique entry done complete
      rw [count_of_stack_frame entry outside]
      have outcome := outcome_native s
      rw [newKey] at outcome
      simp only [Bool.false_eq_true,if_false,if_neg room] at outcome
      unfold update
      rw [outcome]
      simp [oldEntries,entries,count,BitVec.ofNat_toNat]

end Discv5.EntrySet.X86_64
