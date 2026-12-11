import ImportedProofs.Discv5ARM64SHA256Call

namespace Discv5.ARM64.SHA256
open Arm64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

theorem observed_exec_and_enabled (words : List (BitVec 32)) (s out : State)
    (observations : List InstructionObservation)
    (observed : runWordsObserved words s = some (out, observations)) :
    runWords words s = some out ∧ EnabledPath (fun _ => True) words s := by
  induction words generalizing s observations with
  | nil =>
    simp only [runWordsObserved, Option.some.injEq, Prod.mk.injEq] at observed
    exact ⟨congrArg some observed.1, trivial⟩
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWordsObserved, decoded] at observed
    | some instruction =>
      obtain ⟨tail, tailObserved, _⟩ := labeled_observed_cons word rest s out observations instruction decoded observed
      obtain ⟨run, enabled⟩ := ih _ _ tailObserved
      refine ⟨?_, ?_⟩
      · simpa only [runWords, decoded] using run
      · simp only [EnabledPath, decoded]
        exact ⟨trivial, enabled⟩

theorem sha_concurrent_contract (base : Word) (s : State) (message : Crypto.Reference.ByteList)
    (extent : Nat)
    (entry : PermissionViewInputs base s message extent (modelAuthority s.mem))
    (environment : DynamicEnvironment base s extent) :
    ∃ call : ConcurrentCallCore base s message extent (modelAuthority s.mem) environment,
      ScheduledCallGuarantees base s message extent (modelAuthority s.mem) environment call ∧
      ConcurrentReadonlyBorrows base s message extent (modelAuthority s.mem) environment call ∧
      runScheduledToReturn (program base) environment.advance (shaFuel message) 0 (logicalState base s message) =
        some (call.schedule.actualOut, call.observations) :=
  Crypto.ARM64.sha256.equal.concurrentExecution base s message extent (modelAuthority s.mem) entry environment

theorem sha_linked_scheduled (base : Word) (s serialOut : State) (message : Crypto.Reference.ByteList)
    (extent : Nat) (fpcr : BitVec 32) (observations : List InstructionObservation)
    (entry : PermissionViewInputs base s message extent (modelAuthority s.mem))
    (loaded : (program base).CodeLoaded s.mem)
    (linked : LinkedCall base s message extent fpcr serialOut observations)
    (environment : BorrowEnvironment (shaBorrowScope base s extent) (fun _ => True)) (tick : Nat) :
    let code := wholeCallCode (BitVec.ofNat 64 message.bytes.size)
    ∃ out, ScheduledWords environment base tick code s out observations ∧
      runScheduledToReturn (program base) environment.advance (shaFuel message) tick s = some (out, observations) ∧
      RaceFreeScheduledPath environment tick code s observations ∧
      CPUProjection serialOut = CPUProjection out ∧
      SameCellsOn (shaBorrowScope base s extent).protected serialOut.mem out.mem ∧
      ModeledCPUABI s out ∧
      memoryBytes32 out.mem (s.readReg64 .x1) = (Crypto.Reference.sha256 message).2.map UInt8.toBitVec := by
  let count := BitVec.ofNat 64 message.bytes.size
  let code := wholeCallCode count
  obtain ⟨audit, audited⟩ := linked.auditedTrace
  have confinedPath := protectedPath_of_observations _ code s serialOut observations linked.trace
    (safe_observations_protected base s message extent (modelAuthority s.mem) entry audit observations audited.safe)
  obtain ⟨executed, enabled⟩ := observed_exec_and_enabled code s serialOut observations linked.trace
  have inputs := caller_entry_inputs base s message extent (caller_from_view base s message extent entry loaded)
  have path := whole_call_staticPath base s message.bytes inputs serialOut executed linked.running
  have codeProtected (i : Nat) (hi : i < (program base).code.length) :
      (shaBorrowScope base s extent).protected (base + BitVec.ofNat 64 i) := by
    rw [program_code_length] at hi
    exact Or.inl (Or.inr (caller_region_contains_offset (callerImage base) entry.imageValid i hi))
  obtain ⟨out, actualObs, schedule, observed, cpu, cells, _, safe⟩ :=
    schedule_serial_words_safe environment always_enabled_cpu_invariant base codeProtected code tick s serialOut s
      rfl (fun _ _ => rfl) loaded (whole_call_permitted count) path executed linked.running enabled confinedPath
  have traceEq := congrArg (fun x : Option (State × List InstructionObservation) => x.map Prod.snd)
    (observed.symm.trans linked.trace)
  simp only [Option.map_some, Option.some.injEq] at traceEq
  subst actualObs
  have raceFree := scheduled_path_race_free environment schedule safe
    (observed_call_access base s message extent (modelAuthority s.mem) entry audit observations audited.safe)
  have scheduledReturn : runScheduledToReturn (program base) environment.advance (shaFuel message) tick s =
      some (out, observations) := by
    have expanded := concurrent_scheduled_cast environment base tick code
      (wholeCallBeforeReturnCode count ++ [Crypto.ARM64.imageWords[150]!]) s out observations
      (whole_call_final_return count) schedule
    have bound := whole_call_code_bound count
    have sizeBound : message.bytes.size < 2 ^ 64 := by have := entry.length; omega
    have countValue : count.toNat = message.bytes.size := BitVec.toNat_ofNat _ _ |>.trans
      (Nat.mod_eq_of_lt sizeBound)
    rw [countValue] at bound
    have length : (wholeCallBeforeReturnCode count).length + 1 = code.length := by
      unfold code
      conv_rhs => rw [whole_call_final_return, List.length_append, List.length_singleton]
    have done := runScheduledToReturn_of_schedule environment base (wholeCallBeforeReturnCode count)
      Crypto.ARM64.imageWords[150]! .x30 (shaFuel message - code.length) tick s out observations final_return_decode
      (whole_call_without_return count).2 expanded
    rw [length, Nat.add_sub_of_le (show code.length ≤ shaFuel message from bound)] at done
    exact done
  refine ⟨out, schedule, scheduledReturn, raceFree, cpu, cells,
    modeled_abi_of_projection s s serialOut out rfl cpu linked.abi, ?_⟩
  rw [← linked.digest]
  apply Vector.ext
  intro i hi
  simp only [memoryBytes32, Vector.getElem_ofFn]
  unfold Arm64.Memory.read8
  have keyCell := caller_region_contains_offset (callerOutput s) entry.outputValid i hi
  have same := cells _ (Or.inr (Or.inl keyCell))
  change serialOut.mem.cells (s.readReg64 .x1 + BitVec.ofNat 64 i) =
    out.mem.cells (s.readReg64 .x1 + BitVec.ofNat 64 i) at same
  rw [same]

theorem sha_linked_public (base : Word) (left right leftOut rightOut : State)
    (leftMessage rightMessage : Crypto.Reference.ByteList) (leftExtent rightExtent : Nat)
    (leftFP rightFP : BitVec 32) (leftTrace rightTrace : List InstructionObservation)
    (leftEntry : PermissionViewInputs base left leftMessage leftExtent (modelAuthority left.mem))
    (rightEntry : PermissionViewInputs base right rightMessage rightExtent (modelAuthority right.mem))
    (leftCall : LinkedCall base left leftMessage leftExtent leftFP leftOut leftTrace)
    (rightCall : LinkedCall base right rightMessage rightExtent rightFP rightOut rightTrace)
    (context : SameDisclosureContext left right leftMessage rightMessage) :
    leftTrace = rightTrace := by
  obtain ⟨_, hl⟩ := leftCall.auditedTrace
  obtain ⟨_, hr⟩ := rightCall.auditedTrace
  exact (Crypto.ARM64.sha256.equal.publicControlAndAddresses base left right leftMessage rightMessage
    leftExtent rightExtent (modelAuthority left.mem) (modelAuthority right.mem) leftEntry rightEntry
    context _ _ leftTrace rightTrace hl.safe hr.safe).1

end Discv5.ARM64.SHA256
