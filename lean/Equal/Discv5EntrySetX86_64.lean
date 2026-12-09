import Proofs.Discv5EntrySetX86_64Effects
import Proofs.Discv5EntrySetX86_64Native

namespace X86_64.discv5_entry_set
open X86 Discv5.Baseline Discv5.EntrySet Discv5.EntrySet.X86_64

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem equal : Equal requirements := by
  constructor
  · constructor
    · intro g s t events entry done
      exact every_run_result entry done
    · intro g s t events entry done nonzero
      have status := every_run_status entry done
      rw [outcome_native] at status
      have absent : (scan (input s).key (oldEntries s)).2 = false := by
        cases found : (scan (input s).key (oldEntries s)).2 <;>
          simp_all [returnCode]
      have full : count s = capacity := by
        have bound := entry.countBound
        by_cases room : count s < capacity
        · have zero : t.regs.rax = 0#64 := by simpa [absent,room,returnCode] using status
          exact (nonzero zero).elim
        · omega
      obtain ⟨code,outside,writes⟩ := every_full_run_rolls_back entry full absent done
      refine ⟨code,outside,?_⟩
      intro e member
      simpa [FailureWrite,StackWrites,Span] using writes e member
  · intro g s t events entry done
    obtain ⟨sp,kept⟩ := every_run_abi entry _root_.X86_64.discv5_copy.equal done
    exact ⟨done.2.1,done.2.2,sp,kept⟩
  · intro g s t events entry done
    exact every_run_granted entry done
  · exact ⟨fun _ _ entry => bounded_termination entry,fun _ _ entry => native_termination entry⟩
  · intro g h s u t events first second same stable done
    obtain ⟨v,other,completed,_,_⟩ := bounded_termination second
    have traces := public_trace first second same done completed
    subst other
    exact ⟨v,completed,every_run_result second completed⟩
  · intro g h s u t v events other first second same left right
    exact public_trace first second same left right
  · intro g h s u t v events other first second same left right
    exact disclosure first second same left right
  · intro charge g h s u t v events other first second same left right
    exact public_timing first second same left right charge
  · intro g s t events entry done
    exact every_run_effects entry done

end X86_64.discv5_entry_set
