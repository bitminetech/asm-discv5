import Proofs.Discv5IDVerifyARM64Native
import ImportedProofs.Discv5ARM64PeerMemory

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Imported
open Crypto.ARM64.Linked (Operation)
open Crypto.Baseline (BorrowScope CallAccess borrow_accesses_race_free)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Discv5.Hash.ARM64 (ScheduledPath)

open Crypto.ChaCha20.ARM64 (execute)

private theorem operation_keeps_other_cells {op : Instr} (allowed : Operation op) (s : State) (p : BitVec 64)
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


private theorem operations_agree {op : Instr} (allowed : Operation op)
    (region : BitVec 64 → Prop) (s t : State) (cpu : CPUProjection s = CPUProjection t)
    (cells : SameCellsOn region s.mem t.mem) (access : ProtectedAccesses region op s)
    (live : (execInstWithSvc noSyscalls op s).status = .Running) :
    CPUProjection (execInstWithSvc noSyscalls op s) = CPUProjection (execInstWithSvc noSyscalls op t) ∧
      SameCellsOn region (execInstWithSvc noSyscalls op s).mem (execInstWithSvc noSyscalls op t).mem ∧
      GlobalTail (execInstWithSvc noSyscalls op t) = GlobalTail t := by
  cases allowed with
  | localStep localOp => exact Crypto.Poly1305.ARM64.local_interleaving region _ localOp s t cpu cells access live
  | call delta =>
    have projection (v : State) : CPUProjection (execInstWithSvc noSyscalls (.bl delta) v) =
        execInstWithSvc noSyscalls (.bl delta) (CPUProjection v) := by cases v; rfl
    exact ⟨(projection s).trans ((congrArg _ cpu).trans (projection t).symm), cells, rfl⟩
  | pure effect =>
    change CPUProjection (Crypto.ChaCha20.ARM64.execute _ s) =
        CPUProjection (Crypto.ChaCha20.ARM64.execute _ t) ∧
      SameCellsOn region (Crypto.ChaCha20.ARM64.execute _ s).mem (Crypto.ChaCha20.ARM64.execute _ t).mem ∧
      GlobalTail (Crypto.ChaCha20.ARM64.execute _ t) = GlobalTail t
    refine ⟨?_, ?_, effect.keepsPlatform t⟩
    · rw [effect.projects, effect.projects, cpu]
    · rwa [effect.keepsMemory, effect.keepsMemory]

theorem FetchedTrace.live {p : Program} {s t : State} {events : List InstructionObservation}
    (trace : FetchedTrace p s events t) (live : t.status = .Running) : s.status = .Running := by
  cases trace <;> assumption

set_option maxHeartbeats 2000000 in
theorem FetchedTrace.scheduled_for {p : Program} {s t : State}
    {events : List InstructionObservation} {scope : BorrowScope}
    (trace : FetchedTrace p s events t)
    (evaluation : ∀ op s, p.evalInst op s = execInstWithSvc noSyscalls op s)
    (live : t.status = .Running)
    (grants : ∀ e ∈ events, CallAccess scope (observedAccessEvent e))
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ out, ScheduledPath p env tick actual events out ∧
      CPUProjection t = CPUProjection out ∧ SameCellsOn scope.protected t.mem out.mem := by
  induction trace generalizing tick actual with
  | nil => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @cons start finish op rest allowed running fetched tail ih =>
    let advanced := env.advance tick actual
    have access := grants _ List.mem_cons_self
    have advancedCPU : CPUProjection start = CPUProjection advanced :=
      cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected start.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = start.pc := (congrArg State.pc advancedCPU).symm
    have fetchedActual : p.fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := start) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have data : ProtectedAccesses scope.protected op start := by
      intro a present j fit
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, fit, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, fit, rfl⟩)
    have nextLive := tail.live live
    rw [evaluation] at nextLive
    obtain ⟨nextCPU, nextCells, global⟩ := operations_agree
      allowed scope.protected start advanced advancedCPU advancedCells data nextLive
    have runningActual : advanced.status = .Running :=
      (congrArg State.status advancedCPU).symm.trans running
    have observation := observation_of_cpu_projections op start advanced advancedCPU nextCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observation] at safe
    have keepsPeer (p : BitVec 64) (outside : ¬scope.exclusive p) :
        (execInstWithSvc noSyscalls op advanced).mem.cells p = advanced.mem.cells p := by
      apply operation_keeps_other_cells allowed
      rw [← observation]
      exact fun written => outside (access.2.1 p written)
    have permissions (p : BitVec 64) :
        (execInstWithSvc noSyscalls op advanced).mem.perm p = advanced.mem.perm p := by
      cases allowed with
      | localStep localOp => exact Crypto.Poly1305.ARM64.local_permissions _ localOp _ p
      | call _ => rfl
      | pure effects =>
        change (Crypto.ChaCha20.ARM64.execute _ advanced).mem.perm p = advanced.mem.perm p
        rw [effects.keepsMemory]
    have liveCPU : CPUProjection (p.evalInst op start) =
        CPUProjection (execInstWithSvc noSyscalls op advanced) := (evaluation _ _).symm ▸ nextCPU
    have liveCells : SameCellsOn scope.protected (p.evalInst op start).mem
        (execInstWithSvc noSyscalls op advanced).mem := (evaluation _ _).symm ▸ nextCells
    obtain ⟨out, later, regs, mem⟩ := ih live (fun e h => grants e (List.mem_cons_of_mem _ h))
      (tick + 1) _ liveCPU liveCells
    rw [observation]
    exact ⟨out, .step runningActual fetchedActual global safe keepsPeer permissions later, regs, mem⟩

theorem FetchedTrace.scheduled {base : BitVec 64} {layout : LinkLayout} {s t : State}
    {events : List InstructionObservation} {scope : BorrowScope}
    (trace : FetchedTrace (program base layout) s events t) (live : t.status = .Running)
    (grants : ∀ e ∈ events, CallAccess scope (observedAccessEvent e))
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ out, ScheduledPath (program base layout) env tick actual events out ∧
      CPUProjection t = CPUProjection out ∧ SameCellsOn scope.protected t.mem out.mem := by
  exact trace.scheduled_for (wrapper_eval _ _) live grants env tick actual cpu cells

end Discv5.IDVerify.ARM64
