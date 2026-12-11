import ImportedProofs.Discv5HashARM64.Trace

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.Keccak256.ARM64 (Execution ScheduledExecution Invocation MemoryEntry
  roundCode callCode decoded_call_matches)

theorem keccak_schedule_observed {base : Address} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Execution base s code obs out)
    (allowed : code.all permittedInstruction = true) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (granted : ∀ event ∈ obs, CallAccess scope (observedAccessEvent event))
    (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, ScheduledExecution base env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out i tail obs running fetched rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    let advanced := env.advance tick actual
    have access := granted _ List.mem_cons_self
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : (Crypto.Keccak256.ARM64.program base).fetchMem advanced.mem advanced.pc = some i := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected i s := by
      intro a present j hj
      cases w : a.write
      · exact access.1 _ (.inr ⟨a, present, w, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, w, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, _, _, globals⟩ :=
      permitted_projected_instruction_locality scope.protected i allowed.1 s advanced
        advancedCPU advancedCells protect rest.running_after
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections i s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih allowed.2
      (fun event member => granted event (List.mem_cons_of_mem _ member)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed.1 nextRunning nextFetch globals safe later, regs, memory⟩

theorem linked_keccak_scheduled {base : Address} {s out : State}
    {value : Crypto.Reference.ByteList} {extent : Nat} {events : List InstructionObservation}
    (entry : MemoryEntry base s value extent (actualAuthority s.mem))
    (loaded : (Crypto.Keccak256.ARM64.program base).CodeLoaded s.mem)
    (outside : ¬(Crypto.Keccak256.ARM64.callMemory base s extent).scope.protected (s.readReg64 .lr))
    (linked : LinkedKeccak base s value out events)
    (environment : BorrowEnvironment (Crypto.Keccak256.ARM64.callMemory base s extent).scope (fun _ => True))
    (tick : Nat) :
    ∃ scheduled, ScheduledExecution base environment tick s events scheduled ∧
      CPUProjection out = CPUProjection scheduled ∧
      SameCellsOn (Crypto.Keccak256.ARM64.callMemory base s extent).scope.protected out.mem scheduled.mem ∧
      (∀ event ∈ events, CallAccess (Crypto.Keccak256.ARM64.callMemory base s extent).scope (observedAccessEvent event)) := by
  let call : Invocation base := ⟨s, value, extent, actualAuthority s.mem, entry⟩
  obtain ⟨_, official, certified, _, _, _, _, access⟩ :=
    keccak_linked_call entry loaded (stationary call.memory.scope) outside
  obtain ⟨body, binary, actual, _⟩ := linked.native
  obtain ⟨bodyB, binaryB, officialNative, _⟩ := certified.native
  cases Option.some.inj (binaryB.symm.trans binary)
  have same := actual.observed_trace.trans officialNative.observed_trace.symm
  rw [← same] at access
  obtain ⟨resources, separate⟩ := actual_call_entry entry
  obtain ⟨_, _, _, _, _, _, path⟩ := decoded_call_matches binary s value resources separate
  obtain ⟨scheduled, run, agrees, memory⟩ :=
    keccak_schedule_observed actual path.permitted environment access tick s rfl (fun _ _ => rfl)
  exact ⟨scheduled, run, agrees, memory, access⟩

end Discv5.Hash.ARM64
