import ImportedProofs.Discv5RandomARM64.FullTrace
import ImportedProofs.Discv5ARM64PeerMemory

namespace Discv5.Random.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word ScheduledTrace fetch_agrees)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem Trace.scheduled {p : Program} {s out : State} {obs : List InstructionObservation}
    (run : Trace p s obs out) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (bounds : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e))
    (tick : Nat) (actual : State) (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, ScheduledTrace p env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil s running =>
    exact ⟨actual, .done tick actual ((congrArg State.status cpu).symm.trans running), cpu, cells⟩
  | @step s out op obs allowed _ fetched rest ih =>
    let advanced := env.advance tick actual
    have access := bounds (instructionObservation op s) (by simp)
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem :=
      fun a h => (cells a h).trans (env.cells tick actual trivial a h)
    have pc : advanced.pc = s.pc := (congrArg State.pc advancedCPU).symm
    have nextFetch : p.fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_agrees pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected op s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    have live := rest.first_running
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      admitted_interleaves allowed scope.protected s advanced advancedCPU advancedCells protect live
    have afterLive : (execInstWithSvc noSyscalls op advanced).status = .Running :=
      (congrArg State.status afterCPU).symm.trans live
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    have untouched (a : Word) (outside : ¬scope.exclusive a) :
        (execInstWithSvc noSyscalls op advanced).mem.cells a = advanced.mem.cells a := by
      rcases allowed with already | rfl
      · apply Discv5.ARM64.ordinary_keeps_other_cells op already advanced a
        rw [← observations]
        exact fun h => outside (access.2.1 a h)
      · exact congrArg (·.cells a) (select_memory advanced)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ :=
      ih (fun e h => bounds e (List.mem_cons_of_mem _ h)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step (admitted_accesses allowed nextFetch afterLive) globals untouched safe later, regs, memory⟩

end Discv5.Random.ARM64
