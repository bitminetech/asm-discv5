import Proofs.Discv5IPLANX86_64Contract

namespace X86_64.discv5_ip_lan

open X86 Discv5.IPLAN.X86_64 Discv5.Baseline

theorem equal : Equal requirements := by
  constructor
  · intro g s t trace entry finished
    obtain ⟨u, observed, doneRun, _, value, _, _, _⟩ := baselineRun entry
    obtain ⟨rfl, rfl⟩ := doneRun.1.unique finished.1 doneRun.2.1 finished.2.1
    exact value
  · intro g s t trace entry finished
    obtain ⟨u, observed, doneRun, segment, _, sp, _, _⟩ := baselineRun entry
    obtain ⟨rfl, rfl⟩ := doneRun.1.unique finished.1 doneRun.2.1 finished.2.1
    exact ⟨finished.2.1, sp, segment.keep⟩
  · exact fun _ _ _ _ entry finished => runGrants entry finished
  · intro g s entry
    obtain ⟨t, trace, finished, _, _, _, bounded, _⟩ := baselineRun entry
    refine ⟨t, trace, finished, bounded, ?_, ?_⟩
    · intro other observed complete
      exact complete.1.unique finished.1 complete.2.1 finished.2.1
    · intro mid steps replayed
      obtain ⟨tail, order, _⟩ := finished.1.prefix finished.2.1 replayed
      rw [order, List.length_append] at bounded
      omega
  · intro g s t trace entry completed a b outside mid head tail initial suffix split
    have stable := initial.memEffect entry.loaded
    have grants := (runGrants entry completed).1
    apply suffix.peer (stable.symm ▸ entry.loaded) a b
    · intro i fits conflict
      exact outside.1 (conflict ▸ codeByte entry i fits)
    · intro event member p n read i fits conflict
      have covered : event ∈ trace := split.symm ▸ List.mem_append.mpr (Or.inr member)
      rcases ((grants event covered).2.2 p n read i fits).1 with h | h
      · exact outside.2.1 (conflict ▸ h)
      · exact outside.2.2 (conflict ▸ h)
  · exact fun _ _ _ _ _ _ _ _ ea eb pub left right => public_run_equal ea eb pub left right
  · intro ga gb a b af bf ta tb ea eb pub left right
    obtain ⟨u, earlier, doneA, _, valA, _, _, _⟩ := baselineRun ea
    obtain ⟨v, later, doneB, _, valB, _, _, _⟩ := baselineRun eb
    obtain ⟨rfl, rfl⟩ := doneA.1.unique left.1 doneA.2.1 left.2.1
    obtain ⟨rfl, rfl⟩ := doneB.1.unique right.1 doneB.2.1 right.2.1
    rw [valA, valB, pub.family, pub.address]
  · intro cost ga gb a b af bf ta tb ea eb pub left right
    rw [(public_run_equal ea eb pub left right).1]
  · refine ⟨fun _ => instructions_readOnly, ?_⟩
    intro g s t trace entry finished
    obtain ⟨u, expected, doneRun, segment, _, _, _, _⟩ := baselineRun entry
    obtain ⟨rfl, rfl⟩ := doneRun.1.unique finished.1 doneRun.2.1 finished.2.1
    have memory : (kept u).mem = (kept s).mem := congrArg Cpu.mem segment.keep
    exact ⟨segment.keep, memory⟩

end X86_64.discv5_ip_lan
