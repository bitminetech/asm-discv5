import ImportedProofs.Discv5HashARM64.Schedule
import Proofs.Discv5DeriveKeysARM64Native
import ImportedProofs.Discv5MessageDecrypt.ARM64.Schedule

namespace Discv5.DeriveKeys.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Imported
open Crypto.ARM64.Linked (Operation)
open Crypto.Baseline (BorrowScope CallAccess borrow_accesses_race_free)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Discv5.Hash.ARM64 (ScheduledPath)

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
theorem FetchedTrace.scheduled {base : BitVec 64} {layout : LinkLayout} {s t : State}
    {events : List InstructionObservation} {scope : BorrowScope}
    (trace : FetchedTrace (program base layout) s events t) (live : t.status = .Running)
    (grants : ∀ e ∈ events, CallAccess scope (observedAccessEvent e))
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ out, ScheduledPath (program base layout) env tick actual events out ∧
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
    have fetchedActual : (program base layout).fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := start) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have data : ProtectedAccesses scope.protected op start := by
      intro a present j fit
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, fit, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, fit, rfl⟩)
    have nextLive := tail.live live
    rw [wrapper_eval] at nextLive
    obtain ⟨nextCPU, nextCells, global⟩ := operations_agree
      allowed scope.protected start advanced advancedCPU advancedCells data nextLive
    have runningActual : advanced.status = .Running :=
      (congrArg State.status advancedCPU).symm.trans running
    have observation := observation_of_cpu_projections op start advanced advancedCPU nextCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observation] at safe
    have keepsPeer (p : BitVec 64) (outside : ¬scope.exclusive p) :
        (execInstWithSvc noSyscalls op advanced).mem.cells p = advanced.mem.cells p := by
      apply Discv5.MessageDecrypt.ARM64.operation_keeps_other_cells allowed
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
    have liveCPU : CPUProjection ((program base layout).evalInst op start) =
        CPUProjection (execInstWithSvc noSyscalls op advanced) := (wrapper_eval _ _ _ _).symm ▸ nextCPU
    have liveCells : SameCellsOn scope.protected ((program base layout).evalInst op start).mem
        (execInstWithSvc noSyscalls op advanced).mem := (wrapper_eval _ _ _ _).symm ▸ nextCells
    obtain ⟨out, later, regs, mem⟩ := ih live (fun e h => grants e (List.mem_cons_of_mem _ h))
      (tick + 1) _ liveCPU liveCells
    rw [observation]
    exact ⟨out, .step runningActual fetchedActual global safe keepsPeer permissions later, regs, mem⟩

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (local_permissions local_accesses)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

private theorem operation_permissions {op : Arm64.Instr} (admitted : Operation op) (s : Arm64.State)
    (p : Address) : (execute op s).mem.perm p = s.mem.perm p := by
  cases admitted with
  | localStep localOp => exact local_permissions _ localOp s p
  | call => rfl
  | pure effects => rw [effects.keepsMemory]

private theorem operation_accesses {op : Arm64.Instr} (admitted : Operation op) (s : Arm64.State)
    (live : (execute op s).status = .Running) : ∀ a ∈ dataAccesses op s, a.Allowed s.mem := by
  cases admitted with
  | localStep localOp => exact local_accesses _ s localOp live
  | call => simp [dataAccesses]
  | pure effects => simp [effects.noAccess]

private theorem observation_permission {program : Arm64.Program} {scope : BorrowScope} {s : Arm64.State}
    {op : Arm64.Instr} (g : ScopedPermissions scope s.mem) (allowed : Operation op)
    (fetched : program.fetchMem s.mem s.pc = some op)
    (running : (execute op s).status = .Running) :
    CallAccess scope (observedAccessEvent (instructionObservation op s)) := by
  have executable := fetchMem_some_canExec program s.mem s.pc op fetched
  have touch := operation_accesses allowed s running
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro addr (⟨k, hk, rfl⟩ | ⟨a, present, read, k, hk, rfl⟩)
    · exact g.execute _ ((allPerm_true_iff s.mem (·.x) s.pc 4).mp executable k hk)
    · have granted := touch a present
      simp only [DataAccess.Allowed, read, Bool.false_eq_true, if_false, Arm64.Memory.canRead,
        Bool.and_eq_true] at granted
      exact g.read _ ((allPerm_true_iff s.mem (·.r) a.address a.bytes).mp granted.1 k hk)
  · rintro addr ⟨a, present, write, k, hk, rfl⟩
    have granted := touch a present
    simp only [DataAccess.Allowed, write, if_true] at granted
    exact g.write _ ((allPerm_true_iff s.mem (fun p => p.w && !p.x) a.address a.bytes).mp granted k hk)

variable {base : Address} {layout : LinkLayout} {s t : State}
  {xs : List InstructionObservation} {scope : BorrowScope}

theorem FetchedTrace.borrowed (run : FetchedTrace (program base layout) s xs t)
    (live : t.status = .Running) (g : ScopedPermissions scope s.mem) :
    ∀ e ∈ xs, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | nil => simp
  | @cons start finish op rest allowed _ fetched tail ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | hit
    · have next := tail.live live
      rw [wrapper_eval] at next
      exact observation_permission g allowed fetched next
    · apply ih live _ _ hit
      rw [wrapper_eval]
      exact g.transport (operation_permissions allowed _)

theorem FetchedTrace.before {link : Address} (run : FetchedTrace (program base layout) s xs t)
    (outside : s.mem.canExec link 4 = false) : ∀ e ∈ xs, e.pc ≠ link := by
  induction run with
  | nil => simp
  | @cons start finish op rest allowed _ fetched _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | hit
    · have on := fetchMem_some_canExec _ _ _ _ fetched
      intro eq
      change start.pc = link at eq
      rw [eq, outside] at on
      contradiction
    · apply ih _ _ hit
      rw [wrapper_eval]
      exact (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm
        (operation_permissions allowed start) _ link 4).trans outside

theorem Sequence.scheduled {h : Resources layout s} (m : Sequence h t)
    (w : Wrapper layout s) (g : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) :
    ∃ out, ScheduledPath (program s.pc layout) env 0 s m.events out ∧
      CPUProjection t = CPUProjection out ∧ SameCellsOn scope.protected t.mem out.mem := by
  have run := m.native w
  exact run.scheduled m.completed.live (run.borrowed m.completed.live g)
    env 0 s rfl (fun _ _ => rfl)

end Discv5.DeriveKeys.ARM64
