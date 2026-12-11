import ImportedProofs.Discv5ReseedARM64.FullSpec
import ImportedProofs.Discv5ARM64PeerMemory

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem FetchedTrace.firstRunning {p : Program} {s out : State} {obs : List InstructionObservation}
    (r : FetchedTrace p s obs out) : s.status = .Running := by
  cases r <;> assumption

theorem fetch_agrees {p : Program} {s t : State} {op : Instr}
    (pc : t.pc = s.pc) (fetched : p.fetchMem s.mem s.pc = some op)
    (cells : ∀ j : Fin 4, t.mem.cells (s.pc + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.pc + BitVec.ofNat 64 j.val)) :
    p.fetchMem t.mem t.pc = some op := by
  have word := read32_of_cells s.pc cells
  have executable : t.mem.canExec s.pc 4 = s.mem.canExec s.pc 4 := by
    apply Bool.eq_iff_iff.mpr
    simp only [Memory.canExec, allPerm_true_iff]
    have equal (j : Nat) (hj : j < 4) : t.mem.perm (s.pc + BitVec.ofNat 64 j) =
        s.mem.perm (s.pc + BitVec.ofNat 64 j) := by
      unfold Memory.perm
      rw [cells ⟨j, hj⟩]
    exact ⟨fun h j hj => equal j hj ▸ h j hj, fun h j hj => (equal j hj).symm ▸ h j hj⟩
  simpa only [pc, Program.fetchMem, word, executable] using fetched

private theorem branch_projection (s : State) (d : Word) :
    CPUProjection (execInstWithSvc noSyscalls (.bl d) s) =
      execInstWithSvc noSyscalls (.bl d) (CPUProjection s) := by
  cases s
  rfl

theorem ordinary_interleaves {op : Instr} (admit : ordinary op) (footprint : Word → Prop)
    (s t : State) (cpu : CPUProjection s = CPUProjection t)
    (cells : SameCellsOn footprint s.mem t.mem) (access : ProtectedAccesses footprint op s)
    (live : (execInstWithSvc noSyscalls op s).status = .Running) :
    CPUProjection (execInstWithSvc noSyscalls op s) = CPUProjection (execInstWithSvc noSyscalls op t) ∧
      SameCellsOn footprint (execInstWithSvc noSyscalls op s).mem (execInstWithSvc noSyscalls op t).mem ∧
      GlobalTail (execInstWithSvc noSyscalls op t) = GlobalTail t := by
  rcases admit with permitted | ⟨d, rfl⟩
  · obtain ⟨paired, memory, _, _, globals⟩ :=
      permitted_projected_instruction_locality footprint op permitted s t cpu cells access live
    exact ⟨paired, memory, globals⟩
  · refine ⟨?_, cells, rfl⟩
    rw [branch_projection, branch_projection, cpu]

theorem ordinary_accesses (p : Program) (s : State) (op : Instr)
    (admit : ordinary op) (fetched : p.fetchMem s.mem s.pc = some op)
    (running : (execInstWithSvc noSyscalls op s).status = .Running) :
    HardwareAccess p s op := by
  refine ⟨fetchMem_some_canExec p s.mem s.pc op fetched, ?_, fetched⟩
  rcases admit with h | ⟨_, rfl⟩
  · exact permitted_accesses_allowed op s h running
  · simp [dataAccesses]

theorem FetchedTrace.audited {p : Program} {s out : State} {obs : List InstructionObservation}
    (r : FetchedTrace p s obs out) : AuditedTrace p s obs out := by
  induction r with
  | done s running => exact .done _ running
  | @step s out op obs allowed running fetched eval tail ih =>
    have live := tail.firstRunning
    rw [eval] at live ih
    exact .step (ordinary_accesses p s op allowed fetched live) ih

theorem FetchedTrace.scheduled {p : Program} {s out : State} {obs : List InstructionObservation}
    (run : FetchedTrace p s obs out) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (bounds : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e))
    (tick : Nat) (actual : State) (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, ScheduledTrace p env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | done s running =>
    exact ⟨actual, .done tick actual ((congrArg State.status cpu).symm.trans running), cpu, cells⟩
  | @step s out op obs allowed _ fetched eval rest ih =>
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
    have live := rest.firstRunning
    rw [eval] at live ih
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      ordinary_interleaves allowed scope.protected s advanced advancedCPU advancedCells protect live
    have afterLive : (execInstWithSvc noSyscalls op advanced).status = .Running :=
      (congrArg State.status afterCPU).symm.trans live
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    have untouched (a : Word) (outside : ¬scope.exclusive a) :
        (execInstWithSvc noSyscalls op advanced).mem.cells a = advanced.mem.cells a := by
      apply Discv5.ARM64.ordinary_keeps_other_cells op allowed advanced a
      rw [← observations]
      exact fun h => outside (access.2.1 a h)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ :=
      ih (fun e h => bounds e (List.mem_cons_of_mem _ h)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step (ordinary_accesses p advanced op allowed nextFetch afterLive) globals untouched safe later, regs, memory⟩

end Discv5.Reseed.ARM64
