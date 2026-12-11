import Proofs.AES128CTR.ARM64Scheduling

namespace Discv5.SendWhoareyou.ARM64

open Crypto.AES128CTR.ARM64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.Poly1305.ARM64 (LinkedOperation local_interleaving)

theorem operation_interleaves {op : Arm64.Instr} (admitted : LinkedOperation op)
    (protectedRegion : BitVec 64 → Prop) (s t : Arm64.State)
    (cpu : CPUProjection s = CPUProjection t) (memory : SameCellsOn protectedRegion s.mem t.mem)
    (accesses : ProtectedAccesses protectedRegion op s) (live : (execute op s).status = .Running) :
    CPUProjection (execute op s) = CPUProjection (execute op t) ∧
      SameCellsOn protectedRegion (execute op s).mem (execute op t).mem ∧
      GlobalTail (execute op t) = GlobalTail t := by
  cases admitted with
  | localStep allowed => exact local_interleaving protectedRegion _ allowed s t cpu memory accesses live
  | call d =>
    have projection (u : Arm64.State) :
        CPUProjection (execute (.bl d) u) = execute (.bl d) (CPUProjection u) := by
      cases u
      rfl
    refine ⟨?_, memory, rfl⟩
    rw [projection, projection, cpu]

/-- Replay an actual CTR call under its proved access trace. The caller's wider memory
permissions need not give the callee permission to use the caller's other regions. -/
theorem schedule_of_accesses {base : BitVec 64} {s out : Arm64.State}
    {obs : List InstructionObservation} (run : CtrNativeRun base s obs out) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (accesses : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) (tick : Nat)
    (actual : Arm64.State) (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, CtrSchedule base env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out op routine obs allowed running site fetched rest ih =>
    let advanced := env.advance tick actual
    have access := accesses _ (List.mem_cons_self)
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : (routine.program base).fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected op s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      operation_interleaves allowed scope.protected s advanced advancedCPU advancedCells protect rest.first_running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ :=
      ih (fun e h => accesses e (List.mem_cons_of_mem _ h)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

theorem fetched_instruction {a b : Arm64.Program} {memory : Arm64.Memory}
    {pc : BitVec 64} {left right : Arm64.Instr}
    (one : a.fetchMem memory pc = some left) (two : b.fetchMem memory pc = some right) : left = right := by
  unfold Arm64.Program.fetchMem at one two
  split at one
  · contradiction
  split at two
  · contradiction
  split at one
  · contradiction
  split at one
  · contradiction
  simp_all

theorem schedule_until_unique {base : BitVec 64} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {first finishLeft finishRight : Arm64.State}
    {left right : List InstructionObservation} (one : CtrSchedule base env tick first left finishLeft)
    (two : CtrSchedule base env tick first right finishRight) {exit : BitVec 64}
    (leftExit : finishLeft.pc = exit) (rightExit : finishRight.pc = exit)
    (external : ∀ routine : CtrRoutine, (routine.program base).fetch exit = none) :
    left = right ∧ finishLeft = finishRight := by
  induction one generalizing right finishRight with
  | nil tick current =>
    cases two with
    | nil => exact ⟨rfl, rfl⟩
    | @step _ _ _ _ routine _ _ _ site _ _ _ _ =>
      have pc := (congrArg Arm64.State.pc (env.cpu tick current)).trans leftExit
      change (env.advance tick current).pc = exit at pc
      rw [pc, external routine] at site
      contradiction
  | @step tick current output op routine tail allowed running site fetched globals safe rest ih =>
    cases two with
    | nil =>
      have pc := (congrArg Arm64.State.pc (env.cpu tick current)).trans rightExit
      change (env.advance tick current).pc = exit at pc
      rw [pc, external routine] at site
      contradiction
    | @step _ _ _ op' _ tail' _ _ _ fetched' _ _ rest' =>
      have same := fetched_instruction fetched fetched'
      subst op'
      obtain ⟨rfl, rfl⟩ := ih rest' leftExit rightExit
      exact ⟨rfl, rfl⟩

end Discv5.SendWhoareyou.ARM64
