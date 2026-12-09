import Requirements.Discv5WakeupRISCV64

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

theorem prove : Equal requirements := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p actual s base final trace entry done
    exact reference entry.1 entry.2 done
  · intro p actual s base final trace entry done
    obtain ⟨pc, sp, saved, _⟩ := abi entry.1 entry.2 done
    exact ⟨pc, sp, saved⟩
  · intro p actual s base final trace entry done
    exact ⟨memory_safety entry.1 entry.2 done, (memory_frame entry.1 entry.2 done).1⟩
  · intro p actual s base entry
    obtain ⟨final, trace, done, bound, unique⟩ := termination entry.1 entry.2
    exact ⟨final, trace, done, bound, first_return entry.1 entry.2 done, unique⟩
  · constructor
    · intro p actual s base final trace entry done
      exact concurrency entry.1 entry.2 done
    · intro p q e f s u base final trace left right common agreement done
      obtain ⟨v, other, complete, _, unique⟩ := termination right.1 right.2
      have same := public_trace left.1 left.2 right.1 right.2 common done complete
      subst other
      exact ⟨v, complete, reference right.1 right.2 complete⟩
  · intro p q e f s u base t v trace other left right common done done'
    exact public_trace left.1 left.2 right.1 right.2 common done done'
  · intro p q e f s u base t v trace other left right common same done done'
    exact disclosure left.1 left.2 right.1 right.2 common same done done'
  · intro wrapper action p q e f s u base t v trace other left right common done done'
    exact timing wrapper action left.1 left.2 right.1 right.2 common done done'
  · intro p actual s base final trace entry done
    exact (abi entry.1 entry.2 done).2.2.2

end Discv5.Wakeup.RISCV64

theorem RISCV64.discv5_wakeup.equal : Discv5.Baseline.Equal Discv5.Wakeup.RISCV64.requirements :=
  Discv5.Wakeup.RISCV64.prove
