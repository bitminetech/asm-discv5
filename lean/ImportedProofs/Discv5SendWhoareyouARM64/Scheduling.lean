import ImportedProofs.Discv5SendWhoareyouARM64.Pipeline

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.Poly1305.ARM64 (Replay LinkedOperation)

inductive Scheduled (image : Program) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → State → List InstructionObservation → State → Prop where
  | nil (tick : Nat) (s : State) : Scheduled image env tick s [] s
  | step {tick : Nat} {s out : State} {op : Instr} {rest : List InstructionObservation}
      (admitted : LinkedOperation op)
      (live : (env.advance tick s).status = .Running)
      (fetched : image.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (grant : CallAccess scope (observedAccessEvent (instructionObservation op (env.advance tick s))))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (later : Scheduled image env (tick + 1) (execute op (env.advance tick s)) rest out) :
      Scheduled image env tick s (instructionObservation op (env.advance tick s) :: rest) out

theorem schedule_fragment {image : Program} {s out : State} {code : List Instr}
    {obs : List InstructionObservation} (run : Replay image s code obs out) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (allowed : ∀ op ∈ code, LinkedOperation op)
    (accesses : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e))
    (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, Scheduled image env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out op code obs running _ fetched rest ih =>
    let advanced := env.advance tick actual
    have admitted := allowed _ List.mem_cons_self
    have access := accesses _ List.mem_cons_self
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg State.pc advancedCPU).symm
    have nextFetch : image.fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected op s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      operation_interleaves admitted scope.protected s advanced advancedCPU advancedCells protect rest.running
    have nextRunning : advanced.status = .Running := (congrArg State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe access
    obtain ⟨result, later, regs, memory⟩ :=
      ih (fun op h => allowed op (List.mem_cons_of_mem _ h))
        (fun e h => accesses e (List.mem_cons_of_mem _ h)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step admitted nextRunning nextFetch globals access safe later, regs, memory⟩

end Discv5.SendWhoareyou.ARM64
