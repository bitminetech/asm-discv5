import Proofs.Discv5EntrySetX86_64Deterministic
import Proofs.Discv5EntrySetX86_64ReplaceFinish
import Proofs.Discv5EntrySetX86_64FullWrites
import Equal.Discv5CopyX86_64
import Requirements.Discv5EntrySetX86_64

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

theorem exists_and_abi {g : Grants} {s : Cpu} (entry : Entry g s) (checked : CheckedCopy) :
    ∃ t events, Completed s t events ∧ t.regs.rsp = s.regs.rsp+8#64 ∧ keptABI s t := by
  by_cases same : (scan (input s).key (oldEntries s)).2 = true
  · obtain ⟨_,t,_,_,done,_,sp,abi,_,_⟩ := replace_run entry checked same
    exact ⟨t,_,done,sp,abi⟩
  · have newKey : (scan (input s).key (oldEntries s)).2 = false := Bool.eq_false_iff.mpr same
    by_cases room : count s < capacity
    · obtain ⟨t,events,done,_,sp,abi,_⟩ := insert_run entry checked newKey room
      exact ⟨t,events,done,sp,abi⟩
    · have full : count s = capacity := by have bound := entry.countBound; omega
      obtain ⟨t,done,_,sp,abi,_⟩ := full_run entry full newKey
      exact ⟨t,_,done,sp,abi⟩

theorem every_run_abi {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (checked : CheckedCopy) (done : Completed s t events) :
    t.regs.rsp = s.regs.rsp+8#64 ∧ keptABI s t := by
  obtain ⟨u,other,complete,sp,abi⟩ := exists_and_abi entry checked
  obtain ⟨rfl,_⟩ := completed_unique entry done complete
  exact ⟨sp,abi⟩

theorem every_full_run_rolls_back {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (full : count s = capacity)
    (newKey : (scan (input s).key (oldEntries s)).2 = false) (done : Completed s t events) :
    t.regs.rax = 1#64 ∧ (∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a) ∧
      ∀ e ∈ events, StackWrites s e := by
  obtain ⟨u,complete,code,_,_,outside⟩ := full_run entry full newKey
  obtain ⟨rfl,rfl⟩ := completed_unique entry done complete
  exact ⟨code,outside,full_writes_stack entry⟩


theorem outcome_native (s : Cpu) :
    decideUpdate (oldEntries s) (input s).key =
      (if (scan (input s).key (oldEntries s)).2 then Outcome.replaced (selected s)
       else if count s < capacity then Outcome.inserted (selected s) else Outcome.full) := by
  have same := scan_same (input s).key (oldEntries s)
  rw [scan_index] at same
  have sel : selected s = insertionIndex (oldEntries s) (input s).key := scan_index _ _
  rw [← sel] at same
  change ((scan (input s).key (oldEntries s)).2 = true ↔
    ((oldEntries s)[selected s]?).map Discv5.EntrySet.Entry.key = some (input s).key) at same
  unfold decideUpdate
  rw [← sel]
  change (match (oldEntries s)[selected s]? with
    | some old => if old.key = (input s).key then Outcome.replaced (selected s)
        else if (oldEntries s).length < capacity then Outcome.inserted (selected s) else Outcome.full
    | none => if (oldEntries s).length < capacity then Outcome.inserted (selected s) else Outcome.full) = _
  rw [show (oldEntries s).length = count s by simp [oldEntries,entries]]
  split
  · rename_i old available
    rw [available] at same
    by_cases equality : old.key = (input s).key
    · have yes := same.mpr (congrArg some equality)
      rw [if_pos equality,if_pos yes]
    · have no : (scan (input s).key (oldEntries s)).2 ≠ true := fun hit => equality (Option.some.inj (same.mp hit))
      rw [if_neg equality,if_neg no]
  · rename_i absent
    rw [absent] at same
    have no : (scan (input s).key (oldEntries s)).2 ≠ true := fun hit => by cases same.mp hit
    rw [if_neg no]

theorem every_run_status {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (done : Completed s t events) :
    t.regs.rax = returnCode (decideUpdate (oldEntries s) (input s).key) := by
  rw [outcome_native]
  by_cases same : (scan (input s).key (oldEntries s)).2 = true
  · obtain ⟨_,u,_,_,complete,code,_,_,_,_⟩ := replace_run entry _root_.X86_64.discv5_copy.equal same
    obtain ⟨rfl,_⟩ := completed_unique entry done complete
    simpa [same,returnCode] using code
  · have newKey : (scan (input s).key (oldEntries s)).2 = false := Bool.eq_false_iff.mpr same
    by_cases room : count s < capacity
    · obtain ⟨u,other,complete,code,_,_,_⟩ := insert_run entry _root_.X86_64.discv5_copy.equal newKey room
      obtain ⟨rfl,_⟩ := completed_unique entry done complete
      simpa [newKey,room,returnCode] using code
    · have full : count s = capacity := by have bound := entry.countBound; omega
      obtain ⟨u,complete,code,_,_,_⟩ := full_run entry full newKey
      obtain ⟨rfl,_⟩ := completed_unique entry done complete
      simpa [newKey,room,returnCode] using code

end Discv5.EntrySet.X86_64
