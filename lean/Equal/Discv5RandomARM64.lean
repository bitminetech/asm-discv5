import Requirements.Discv5RandomARM64

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word read64_eq_of_cells)

theorem scheduled_functional {base sha copy : Word} {calls : BranchWords} {s serial out : State}
    (entry : Entry base sha copy calls s) (ref : Functional s serial)
    (memory : SameCellsOn (scope base sha copy s).protected serial.mem out.mem) : Functional s out := by
  constructor
  · rw [← ref.counter]
    symm
    apply read64_eq_of_cells
    intro i
    exact memory _ (.inr (.inr (.inl (caller_region_contains_offset (callerCounterRegion s)
      (caller_counter_valid entry.rootValid) i.val i.isLt))))
  · intro i hi
    rw [← ref.bytes i hi]
    unfold Memory.read8
    rw [memory _ (.inr (.inr (.inr (caller_region_contains_offset (callerOutputRegion s)
      entry.outputValid i hi))))]

end Discv5.Random.ARM64

namespace ARM64.discv5_random
open Discv5.Random.ARM64 Arm64 Crypto.ARM64.Imported

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro _ _ _ _ _ _ _ entry done
    exact (done.result entry).serial.functional
  · intro _ _ _ _ _ _ _ entry done
    have valid := (done.result entry).serial
    exact ⟨valid.returnedTo,valid.abi⟩
  · intro _ _ _ _ _ _ _ entry done
    have valid := done.result entry
    exact ⟨valid.serial.frame,trace_preserves_perm valid.bounded.run,valid.bounded.grants⟩
  · constructor
    · intro _ _ _ _ _ entry
      obtain ⟨out,events,done,result⟩ := completed_exists entry
      exact ⟨out,events,done,result.serial.ready,result.serial.returnedTo⟩
    · intro _ _ _ _ _ _ _ _ _ left right
      exact Option.some.inj (left.symm.trans right)
  · intro base sha copy calls s serial events entry done env tick actual cpu cells
    have valid := done.result entry
    obtain ⟨out,scheduled,outCPU,outCells⟩ := valid.bounded.run.scheduled env valid.bounded.grants tick actual cpu cells
    exact ⟨out,scheduled,outCPU,outCells,
      modeled_abi_of_projection actual s serial out cpu outCPU valid.serial.abi,
      (congrArg State.pc outCPU).symm.trans valid.serial.returnedTo,
      scheduled_functional entry valid.serial.functional outCells⟩
  · intro _ _ _ _ s t l r _ _ leftEntry rightEntry shared leftDone rightDone
    have left := leftDone.result leftEntry
    have right := rightDone.result rightEntry
    exact ⟨left.public_trace leftEntry rightEntry shared right,
      left.serial.returnedTo.trans (shared.returnPC.trans right.serial.returnedTo.symm),
      left.serial.abi.stack.trans (shared.stack.trans right.serial.abi.stack.symm)⟩
  · intro _ _ _ _ s t l r _ _ leftEntry rightEntry leftDone rightDone key counter length
    have left := (leftDone.result leftEntry).serial.functional
    have right := (rightDone.result rightEntry).serial.functional
    refine ⟨?_,?_⟩
    · rw [left.counter,right.counter,counter,length]
    · intro i hi
      rw [left.bytes i hi, right.bytes i (length ▸ hi),key,counter]
  · intro cost _ _ _ _ _ _ _ _ _ _ leftEntry rightEntry shared leftDone rightDone
    rw [(leftDone.result leftEntry).public_trace leftEntry rightEntry shared (rightDone.result rightEntry)]
  · intro _ _ _ _ _ _ _ entry done
    have valid := done.result entry
    exact ⟨valid.bounded.run,valid.serial.platform⟩

end ARM64.discv5_random
