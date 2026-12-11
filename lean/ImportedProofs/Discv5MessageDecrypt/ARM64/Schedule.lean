import ImportedProofs.Discv5MessageDecrypt.ARM64.Link
import ImportedProofs.Discv5ARM64PeerMemory

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (BorrowScope CallAccess borrow_accesses_race_free)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.ChaCha20.ARM64 (execute)

private theorem operation_interleaves {op : Instr} (allowed : Operation op)
    (region : BitVec 64 → Prop) (s t : State) (cpu : CPUProjection s = CPUProjection t)
    (cells : SameCellsOn region s.mem t.mem) (accesses : ProtectedAccesses region op s)
    (live : (execute op s).status = .Running) :
    CPUProjection (execute op s) = CPUProjection (execute op t) ∧
      SameCellsOn region (execute op s).mem (execute op t).mem ∧
      GlobalTail (execute op t) = GlobalTail t := by
  cases allowed with
  | localStep localOp => exact Crypto.Poly1305.ARM64.local_interleaving region _ localOp s t cpu cells accesses live
  | call delta =>
    have projection (v : State) : CPUProjection (execute (.bl delta) v) =
        execute (.bl delta) (CPUProjection v) := by cases v; rfl
    exact ⟨(projection s).trans ((congrArg _ cpu).trans (projection t).symm), cells, rfl⟩
  | pure effect =>
    refine ⟨?_, ?_, effect.keepsPlatform t⟩
    · rw [effect.projects, effect.projects, cpu]
    · rwa [effect.keepsMemory, effect.keepsMemory]

/-- Lift exact memory-fetched instructions with explicit call grants. The
presence of ambient mappings does not change which addresses are borrowed. -/
theorem LinkedExecution.schedule_granted {Image : Type} {images : Image → Program}
    {scope : BorrowScope} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution images s events out)
    (grants : ∀ e ∈ events, CallAccess scope (observedAccessEvent e))
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ result, LinkedSchedule images env tick actual events result ∧
      CPUProjection out = CPUProjection result ∧ SameCellsOn scope.protected out.mem result.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out op routine events allowed live site fetched rest ih =>
    let advanced := env.advance tick actual
    have access := grants _ List.mem_cons_self
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg State.pc advancedCPU).symm
    have fetch : (images routine).fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have holds : ProtectedAccesses scope.protected op s := by
      intro a present j fit
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, fit, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, fit, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      operation_interleaves allowed scope.protected s advanced advancedCPU advancedCells holds rest.first_running
    have nextRunning : advanced.status = .Running := (congrArg State.status advancedCPU).symm.trans live
    have observation := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observation] at safe
    obtain ⟨result, later, regs, memory⟩ :=
      ih (fun e h => grants e (List.mem_cons_of_mem _ h)) (tick + 1) _ afterCPU afterMem
    rw [observation]
    exact ⟨result, .step allowed nextRunning (by rwa [pc]) fetch globals safe later, regs, memory⟩

theorem LinkedSchedule.append {Image : Type} {images : Image → Program}
    {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {s t out : State} {first last : List InstructionObservation} {tick : Nat}
    (head : LinkedSchedule images env tick s first t)
    (tail : LinkedSchedule images env (tick + first.length) t last out) :
    LinkedSchedule images env tick s (first ++ last) out := by
  induction head with
  | nil => exact tail
  | @step tick s out op routine rest allowed running site fetched globals safe previous ih =>
    simp only [List.length_cons] at tail
    have timing : tick + (rest.length + 1) = (tick + 1) + rest.length := by omega
    rw [timing] at tail
    exact @LinkedSchedule.step Image images scope env tick s _ op routine (rest ++ last)
      allowed running site fetched globals safe (ih tail)

theorem operation_keeps_other_cells {op : Instr} (allowed : Operation op) (s : State) (p : BitVec 64)
    (outside : ¬ (observedAccessEvent (instructionObservation op s)).writes p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | localStep localOp =>
    rcases Crypto.Poly1305.ARM64.local_cases localOp with ordinary | extra
    · exact Discv5.ARM64.ordinary_keeps_other_cells op (.inl ordinary) s p outside
    · cases op <;> simp only [Crypto.Poly1305.ARM64.extraScalar, Bool.false_eq_true] at extra
      all_goals simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
      all_goals repeat' split
      all_goals simp [State.writeReg]
  | call => rfl
  | pure effects => rw [effects.keepsMemory]

theorem LinkedExecution.keeps_other_cells {Image : Type} {images : Image → Program}
    {s out : State} {events : List InstructionObservation} (run : LinkedExecution images s events out)
    (p : BitVec 64) (away : ∀ e ∈ events, ¬ (observedAccessEvent e).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s out op routine events allowed _ _ _ _ ih =>
    exact (ih (fun e h => away e (List.mem_cons_of_mem _ h))).trans
      (operation_keeps_other_cells allowed s p (away _ List.mem_cons_self))

theorem LinkedExecution.keeps_read {Image : Type} {images : Image → Program} {s out : State}
    {events : List InstructionObservation} (run : LinkedExecution images s events out)
    (p : BitVec 64) (n : Nat) (grant : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  induction run with
  | nil => exact grant
  | step form _ _ _ _ ih =>
    apply ih
    cases form with
    | localStep selected => exact Crypto.Poly1305.ARM64.local_keeps_read _ selected _ p n grant
    | call => exact grant
    | pure effect => rwa [effect.keepsMemory]

theorem LinkedExecution.keeps_write {Image : Type} {images : Image → Program} {s out : State}
    {events : List InstructionObservation} (run : LinkedExecution images s events out)
    (p : BitVec 64) (grant : s.mem.canWrite p 1 = true) : out.mem.canWrite p 1 = true := by
  simpa only [Memory.canWrite, Memory.allPerm, run.keeps_permissions] using grant

end Discv5.MessageDecrypt.ARM64
