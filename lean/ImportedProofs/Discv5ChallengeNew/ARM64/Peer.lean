import ImportedProofs.Discv5ChallengeNew.ARM64.Function
import ImportedProofs.Discv5ARM64PeerMemory

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Baseline (BorrowScope CallAccess borrow_accesses_race_free)
open Discv5.Reseed.ARM64 (fetch_agrees)

set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

theorem Replay.start_live {base : Word} {s t : State} {events}
    (r : Replay base s events t) (live : t.status = .Running) : s.status = .Running := by
  cases r
  · exact live
  · assumption

theorem Operation.interleaves {op : Instr} (allowed : Operation op) (footprint : Word → Prop)
    (s t : State) (cpu : CPUProjection s = CPUProjection t)
    (cells : SameCellsOn footprint s.mem t.mem)
    (access : ProtectedAccesses footprint op s) (live : (execute op s).status = .Running) :
    CPUProjection (execute op s) = CPUProjection (execute op t) ∧
      SameCellsOn footprint (execute op s).mem (execute op t).mem ∧
      GlobalTail (execute op t) = GlobalTail t := by
  cases allowed with
  | localStep op => exact Crypto.Poly1305.ARM64.local_interleaving footprint _ op s t cpu cells access live
  | branchLink offset =>
    have commute (a : State) : CPUProjection (execute (.bl offset) a) = execute (.bl offset) (CPUProjection a) :=
      by cases a; rfl
    exact ⟨(commute s).trans ((congrArg _ cpu).trans (commute t).symm), cells, rfl⟩
  | testBit w set r bit delta =>
    have commute (a : State) :
        CPUProjection (execute (.tbz w set r bit delta) a) = execute (.tbz w set r bit delta) (CPUProjection a) := by
      have value : (CPUProjection a).readReg64 r = a.readReg64 r := by cases a; cases r <;> rfl
      simp only [execute, execInstWithSvc, value]
      split <;> cases a <;> rfl
    have keeps (a : State) : (execute (.tbz w set r bit delta) a).mem = a.mem ∧
        GlobalTail (execute (.tbz w set r bit delta) a) = GlobalTail a := by
      simp only [execute, execInstWithSvc]
      split <;> exact ⟨rfl, rfl⟩
    rw [(keeps s).1, (keeps t).1]
    exact ⟨(commute s).trans ((congrArg _ cpu).trans (commute t).symm), cells, (keeps t).2⟩
  | binary w op dest lhs rhs =>
    have commute (a : State) :
        CPUProjection (execute (.dataProc2 w op dest lhs rhs) a) =
          execute (.dataProc2 w op dest lhs rhs) (CPUProjection a) := by
      cases a
      cases w <;> cases dest <;> rfl
    have keeps (a : State) :
        (execute (.dataProc2 w op dest lhs rhs) a).mem = a.mem ∧
        GlobalTail (execute (.dataProc2 w op dest lhs rhs) a) = GlobalTail a := by
      cases w <;> cases dest <;> exact ⟨rfl, rfl⟩
    rw [(keeps s).1, (keeps t).1]
    exact ⟨(commute s).trans ((congrArg _ cpu).trans (commute t).symm), cells, (keeps t).2⟩

theorem Replay.platform {base : Word} {s t : State} {events}
    (r : Replay base s events t) (live : t.status = .Running) : GlobalTail t = GlobalTail s := by
  induction r with
  | nil => rfl
  | @retire s t op obs allowed running fetched rest ih =>
    have stepLive : (execute op s).status = .Running := (congrArg State.status (wrapper_eval base op s)).symm.trans
      (rest.start_live live)
    have effect := (allowed.interleaves (fun _ => True) s s rfl
      (fun _ _ => rfl) (fun _ _ _ _ => trivial) stepLive).2.2
    exact (ih live).trans ((congrArg GlobalTail (wrapper_eval base op s)).trans effect)

theorem Operation.preserves_outside {op : Instr} (allowed : Operation op) (s : State) (p : Word)
    (outside : ¬ (observedAccessEvent (instructionObservation op s)).writes p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | localStep op =>
    rcases Crypto.Poly1305.ARM64.local_cases op with ordinary | extra
    · exact Discv5.ARM64.ordinary_keeps_other_cells _ (.inl ordinary) s p outside
    · rename_i i
      cases i <;> simp only [Crypto.Poly1305.ARM64.extraScalar, Bool.false_eq_true] at extra
      all_goals simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
      all_goals repeat' split
      all_goals simp [State.writeReg]
  | branchLink => rfl
  | testBit => simp only [execute, execInstWithSvc]; split <;> rfl
  | binary w op dest lhs rhs => cases w <;> cases dest <;> rfl

theorem Operation.hardware {p : Program} {s : State} {op : Instr} (allowed : Operation op)
    (fetched : p.fetchMem s.mem s.pc = some op)
    (running : (execute op s).status = .Running) :
    Discv5.Reseed.ARM64.HardwareAccess p s op := by
  refine ⟨fetchMem_some_canExec p s.mem s.pc _ fetched, ?_, fetched⟩
  cases allowed with
  | localStep allowed => exact Crypto.Poly1305.ARM64.local_accesses _ s allowed running
  | branchLink | testBit | binary => simp [dataAccesses]

theorem Replay.schedule {base : Word} {s t : State} {events}
    (r : Replay base s events t) (live : t.status = .Running) {grant : BorrowScope}
    (env : BorrowEnvironment grant (fun _ => True))
    (granted : ∀ e ∈ events, CallAccess grant (observedAccessEvent e))
    (tick : Nat) (actual : State) (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn grant.protected s.mem actual.mem) :
    ∃ result, Discv5.Reseed.ARM64.ScheduledTrace (program base) env tick actual events result ∧
      CPUProjection t = CPUProjection result ∧ SameCellsOn grant.protected t.mem result.mem := by
  induction r generalizing tick actual with
  | nil s =>
    exact ⟨actual, .done tick actual ((congrArg State.status cpu).symm.trans live), cpu, cells⟩
  | @retire s t op events allowed running fetched rest ih =>
    let advanced := env.advance tick actual
    have access := granted _ List.mem_cons_self
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn grant.protected s.mem advanced.mem :=
      fun p h => (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg State.pc advancedCPU).symm
    have nextFetch : (program base).fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_agrees pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses grant.protected op s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    have stepLive : (execute op s).status = .Running :=
      (congrArg State.status (wrapper_eval base op s)).symm.trans (rest.start_live live)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      allowed.interleaves grant.protected s advanced advancedCPU advancedCells protect stepLive
    have afterLive : (execute op advanced).status = .Running :=
      (congrArg State.status afterCPU).symm.trans stepLive
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have raceFree := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    have untouched (p : Word) (outside : ¬grant.exclusive p) :
        (execute op advanced).mem.cells p = advanced.mem.cells p := by
      apply allowed.preserves_outside advanced p
      rw [← observations]
      exact fun wrote => outside (access.2.1 p wrote)
    rw [observations] at raceFree
    have same := wrapper_eval base op s
    obtain ⟨result, later, regs, mem⟩ :=
      ih live (fun e heard => granted e (List.mem_cons_of_mem _ heard)) (tick + 1) _
        (same.symm ▸ afterCPU) (same.symm ▸ afterMem)
    rw [observations]
    exact ⟨result, .step (allowed.hardware nextFetch afterLive) globals untouched raceFree later, regs, mem⟩

theorem Functional.transfer {s serial actual : State} {sha calls} (entry : Entry s sha calls)
    (functional : Functional s serial)
    (cells : SameCellsOn (scope s sha).protected serial.mem actual.mem) : Functional s actual := by
  have slot (i : Nat) (bound : i < 136) :
      actual.mem.cells (challenge s + BitVec.ofNat 64 i) =
        serial.mem.cells (challenge s + BitVec.ofNat 64 i) :=
    (cells _ (.inr ⟨slotLoan s, by simp, slot_offset_in entry bound⟩)).symm
  obtain ⟨sender, endpoint, sent, clear, counter⟩ := functional
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (byte_same (slot i.val (by have := i.isLt; omega))).trans (sender i)
  · intro i
    apply Eq.trans _ (endpoint i)
    apply byte_same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot (32+i.val) (by have := i.isLt; omega)
  · apply Eq.trans _ sent
    apply Discv5.Reseed.ARM64.read64_eq_of_cells
    intro i
    rw [sentAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot (64+i.val) (by have := i.isLt; omega)
  · intro i bound
    apply Eq.trans _ (clear i bound)
    apply byte_same
    rw [clearAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    have len : (reference (input s)).clear.length = 63 := clearBytes_length _ _ _ _
    exact slot (72+i) (by change i < (reference (input s)).clear.length at bound; omega)
  · apply Eq.trans _ counter
    apply Discv5.Reseed.ARM64.read64_eq_of_cells
    intro i
    exact (cells _ (.inr ⟨counterBytes s, by simp,
      caller_region_contains_offset _ entry.counterValid i.val i.isLt⟩)).symm

/-- Execute the exact linked ChallengeNew under any peer whose accesses agree with
the caller's shared and exclusive grants. The native trace fixes the number of
peer advances and preserves the protected memory of the serial result. -/
theorem challenge_schedule {s actual : State} {sha calls} (entry : Entry s sha calls)
    (env : BorrowEnvironment (scope s sha) (fun _ => True)) (tick : Nat)
    (cpu : CPUProjection s = CPUProjection actual)
    (mem : SameCellsOn (scope s sha).protected s.mem actual.mem) :
    ∃ serial result events, CallStages s serial events ∧
      Discv5.Reseed.ARM64.ScheduledTrace (program s.pc) env tick actual events result ∧
      CPUProjection serial = CPUProjection result ∧
      SameCellsOn (scope s sha).protected serial.mem result.mem ∧
      result.pc = s.readReg64 .lr ∧ ModeledCPUABI actual result ∧ Functional s result := by
  obtain ⟨serial, events, stage, grants⟩ := serial_stages entry
  obtain ⟨out, scheduled, registers, protectedCells⟩ :=
    stage.path.schedule stage.running env grants.access tick actual cpu mem
  exact ⟨serial, out, events, stage, scheduled, registers, protectedCells,
    (congrArg State.pc registers).symm.trans stage.ip,
    modeled_abi_of_projection actual s serial out cpu registers stage.abi,
    Functional.transfer entry (serial_functional entry stage) protectedCells⟩

end Discv5.ChallengeNew.ARM64
