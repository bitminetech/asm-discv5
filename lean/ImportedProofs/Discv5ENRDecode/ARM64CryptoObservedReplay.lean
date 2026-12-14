import ImportedProofs.Discv5ENRDecode.ARM64ObservedReplay

namespace Discv5.ENRDecode.ARM64

open Arm64
open Crypto.ARM64.Imported Crypto.ARM64.Linked

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

private theorem pure_setMem {inst : Instr} (pure : PureOperation inst)
    (s : State) (m : Memory) : replayExec inst (s.setMem m) = (replayExec inst s).setMem m := by
  let real := replayExec inst s
  let changed := replayExec inst (s.setMem m)
  have cpu : CPUProjection changed = CPUProjection real := by
    change CPUProjection (Crypto.ChaCha20.ARM64.execute _ _) =
      CPUProjection (Crypto.ChaCha20.ARM64.execute _ _)
    rw [pure.projects, pure.projects]
    rfl
  have global : GlobalTail changed = GlobalTail real := by
    change GlobalTail (Crypto.ChaCha20.ARM64.execute _ _) =
      GlobalTail (Crypto.ChaCha20.ARM64.execute _ _)
    rw [pure.keepsPlatform, pure.keepsPlatform]
    rfl
  have memory : changed.mem = m := pure.keepsMemory (s.setMem m)
  have recover (q : State) : (CPUOverlay (CPUProjection q) (GlobalTail q)).setMem q.mem = q := by
    cases q
    rfl
  change changed = real.setMem m
  calc
    changed = (CPUOverlay (CPUProjection changed) (GlobalTail changed)).setMem changed.mem := (recover _).symm
    _ = (CPUOverlay (CPUProjection real) (GlobalTail real)).setMem m := by rw [cpu, global, memory]
    _ = real.setMem m := (locality_setMem_twice _ real.mem _).symm.trans
      (congrArg (fun t : State => t.setMem m) (recover real))

theorem cryptoOperation_replay {inst : Instr} (allowed : Operation inst) (paint : BitVec 64 → Bool)
    (s : State) (ready : ReadBeforeStep s.mem paint inst s) :
    replayExec inst (s.setMem (eagerOn paint s.mem)) =
      (replayExec inst s).setMem (eagerOn paint (replayExec inst s).mem) := by
  cases allowed with
  | localStep localOp => exact eagerOn_exec _ _ _ (cryptoReplayClass _ localOp) ready
  | call => exact eagerOn_exec _ _ _ .call ready
  | pure effect =>
    exact (pure_setMem effect s _).trans
      (congrArg (fun m => (replayExec inst s).setMem m)
        (congrArg (eagerOn paint) (effect.keepsMemory s).symm))

def accessBytes (access : DataAccess) : List (BitVec 64) :=
  (List.range access.bytes).map (fun i => access.address + BitVec.ofNat 64 i)

def observationAccesses (event : InstructionObservation) : Rlp.Baseline.Event :=
  { pc := event.pc, sp := event.sp, fetched := [], timingInputs := [],
    reads := (event.accesses.filter (! ·.write)).flatMap accessBytes,
    writes := (event.accesses.filter (·.write)).flatMap accessBytes }

private theorem dataAccesses_setMem (inst : Instr) (s : State) (m : Memory) :
    dataAccesses inst (s.setMem m) = dataAccesses inst s := by
  cases inst <;> simp [dataAccesses]

theorem observed_setMem {inst : Instr} (paint : BitVec 64 → Bool)
    (s : State) (exec : replayExec inst (s.setMem (eagerOn paint s.mem)) =
      (replayExec inst s).setMem (eagerOn paint (replayExec inst s).mem)) :
    instructionObservation inst (s.setMem (eagerOn paint s.mem)) = instructionObservation inst s := by
  unfold instructionObservation
  change InstructionObservation.mk s.pc
      (replayExec inst (s.setMem (eagerOn paint s.mem))).pc s.sp
      (replayExec inst (s.setMem (eagerOn paint s.mem))).sp
      (dataAccesses inst (s.setMem (eagerOn paint s.mem))) =
    InstructionObservation.mk s.pc (replayExec inst s).pc s.sp (replayExec inst s).sp
      (dataAccesses inst s)
  rw [exec, dataAccesses_setMem]
  rfl

private theorem accessReads (inst : Instr) (s : State) :
    (observationAccesses (instructionObservation inst s)).reads = (Rlp.ARM64.observation inst s).reads := rfl

theorem ready_instruction {inst : Instr} (paint : BitVec 64 → Bool) (s : State)
    (known : BitVec 64 → Prop)
    (clean : ∀ a, known a → s.mem.isLazyFree a = false)
    (ready : ∀ a ∈ (observationAccesses (instructionObservation inst
      (s.setMem (eagerOn paint s.mem)))).reads, paint a = true → known a) :
    ReadBeforeStep s.mem paint inst s := by
  apply readBefore_of_observation
  intro a member tag
  have sameReads : (observationAccesses (instructionObservation inst (s.setMem (eagerOn paint s.mem)))).reads =
      (observationAccesses (instructionObservation inst s)).reads := by
    unfold observationAccesses instructionObservation
    rw [dataAccesses_setMem]
  apply clean a
  apply ready a _ tag
  rw [sameReads, accessReads]
  exact member

private theorem cryptoOperation_eager {inst : Instr} (allowed : Operation inst)
    (s : State) (a : BitVec 64) (live : (replayExec inst s).status = .Running)
    (ready : Written (fun a => s.mem.isLazyFree a = false)
      (observationAccesses (instructionObservation inst s)) a) :
    (replayExec inst s).mem.isLazyFree a = false := by
  have eager : s.mem.isLazyFree a = false ∨ a ∈ (Rlp.ARM64.observation inst s).writes := ready
  cases allowed with
  | localStep op => exact replayExec_eager_of_class _ _ _ (cryptoReplayClass _ op) live eager
  | call => exact replayExec_eager_of_class _ _ _ .call live eager
  | pure op =>
    have mem : (replayExec inst s).mem = s.mem := op.keepsMemory s
    rw [mem]
    simpa [Rlp.ARM64.observation, op.noAccess] using eager

/-- The original-memory refinement for the shared linked crypto execution
preserves the exact observed instruction sequence and access geometry. -/
theorem replayCryptoPath {Image : Type} {imageAt : Image → Program} {before final : State}
    {trace : List InstructionObservation} (path : LinkedExecution imageAt before trace final)
    (paint : BitVec 64 → Bool) :
    ∀ (s : State) (known : BitVec 64 → Prop),
      before = s.setMem (eagerOn paint s.mem) →
      (∀ a, known a → s.mem.isLazyFree a = false) →
      ReplayReady paint known (trace.map observationAccesses) →
      ∃ result, LinkedExecution imageAt s trace result ∧
        final = result.setMem (eagerOn paint result.mem) ∧
        ∀ a, replayWritten known (trace.map observationAccesses) a → result.mem.isLazyFree a = false := by
  induction path with
  | nil ghost live =>
    intro s known initial clean _
    subst ghost
    exact ⟨s, .nil s live, rfl, clean⟩
  | @step ghost final inst routine events allowed running site fetched tail ih =>
    intro s known initial clean ready
    subst ghost
    have reads := ready_instruction paint s known clean ready.1
    have next := cryptoOperation_replay allowed paint s reads
    have obs := observed_setMem paint s next
    simp only [List.map_cons, obs] at ready ⊢
    have live := tail.first_running
    change (replayExec inst (s.setMem (eagerOn paint s.mem))).status = .Running at live
    rw [next] at live
    have nextClean : ∀ a, Written known (observationAccesses (instructionObservation inst s)) a →
        (replayExec inst s).mem.isLazyFree a = false := by
      intro a available
      apply cryptoOperation_eager allowed s a live
      exact available.imp (clean a) id
    obtain ⟨out, rest, same, eager⟩ := ih (replayExec inst s) _ next nextClean ready.2
    have actualFetch : (imageAt routine).fetchMem s.mem s.pc = some inst := by
      change (imageAt routine).fetchMem (eagerOn paint s.mem) s.pc = some inst at fetched
      rwa [eagerOn_fetchMem] at fetched
    exact ⟨out, .step allowed running site actualFetch rest, same, eager⟩

theorem observationWrites_iff (event : InstructionObservation) (a : BitVec 64) :
    a ∈ (observationAccesses event).writes ↔ (observedAccessEvent event).writes a := by
  change a ∈ (event.accesses.filter (·.write)).flatMap accessBytes ↔
    ∃ access ∈ event.accesses, access.write = true ∧ ∃ i < access.bytes, a = access.address + BitVec.ofNat 64 i
  simp only [List.mem_flatMap, List.mem_filter, accessBytes, List.mem_map, List.mem_range, and_assoc]
  constructor
  · rintro ⟨access, member, store, i, fit, rfl⟩
    exact ⟨access, member, store, i, fit, rfl⟩
  · rintro ⟨access, member, store, i, fit, rfl⟩
    exact ⟨access, member, store, i, fit, rfl⟩

theorem cryptoUnwritten {Image : Type} {imageAt : Image → Program} {before final : State}
    {events : List InstructionObservation} (path : LinkedExecution imageAt before events final)
    (a : BitVec 64) (outside : ∀ event ∈ events, ¬ (observedAccessEvent event).writes a) :
    final.mem.cells a = before.mem.cells a := by
  induction path with
  | nil => rfl
  | @step s _ inst _ events allowed _ _ _ tail ih =>
    have after := ih (fun e h => outside e (List.mem_cons_of_mem _ h))
    have untouched : a ∉ (Rlp.ARM64.observation inst s).writes :=
      fun wrote => outside _ List.mem_cons_self ((observationWrites_iff _ _).mp wrote)
    have live : (replayExec inst s).status = .Running := tail.first_running
    apply after.trans
    cases allowed with
    | localStep op => exact replayExec_cellsOutside s _ a (cryptoReplayClass _ op) live untouched
    | call => rfl
    | pure op => exact congrArg (·.cells a) (op.keepsMemory s)


end Discv5.ENRDecode.ARM64
