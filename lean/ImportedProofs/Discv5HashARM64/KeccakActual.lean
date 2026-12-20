import ImportedProofs.Discv5HashARM64.Keccak

namespace Discv5.Hash.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Keccak256.ARM64
open Crypto.Keccak256 (wordAddress wordAddress_byte wordAddress_distance)
set_option maxRecDepth 32768
set_option maxHeartbeats 22000000
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

abbrev actualAuthority := Crypto.Keccak256.machineAuthority

theorem actual_call_entry {base : Address} {cpu : Arm64.State} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : MemoryEntry base cpu message extent (actualAuthority cpu.mem)) :
    CallEntry base cpu message ∧
      ∀ i : Fin 32, OutsideFrameWords (frameBase cpu) (cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) :=
  original_call_entry entry

structure LinkedKeccak (base : Address) (child : Arm64.State) (m : Crypto.Reference.ByteList)
    (out : Arm64.State) (events : List InstructionObservation) : Prop where
  native : ∃ code, roundCode = some code ∧
    Execution base child (callCode code m.bytes) events out ∧
    runToReturn (Crypto.Keccak256.ARM64.program base) (callCode code m.bytes).length child = some out
  abi : ModeledCPUABI child out
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = child.readReg64 .lr
  running : out.status = .Running
  digest : memoryBytes32 out.mem (child.readReg64 .x1) =
    (Crypto.Reference.keccak256 m).2.map UInt8.toBitVec
  frame : ∀ p, OutsideFrameWords (frameBase child) p → 32 ≤ (p - child.readReg64 .x1).toNat →
    out.mem.cells p = child.mem.cells p

private theorem scheduled_return_unique {base ret : Address} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s a b : Crypto.ARM64.CallFrame.State}
    {left right : List InstructionObservation}
    (first : ScheduledExecution base env tick s left a) (second : ScheduledExecution base env tick s right b)
    (lReturn : a.cpu.pc = ret) (rReturn : b.cpu.pc = ret) (outside : ¬scope.protected ret)
    (lAccess : ∀ event ∈ left, CallAccess scope (observedAccessEvent event))
    (rAccess : ∀ event ∈ right, CallAccess scope (observedAccessEvent event)) :
    a = b ∧ left = right := by
  have atSite (tick : Nat) (s : Arm64.State) (i : Arm64.Instr) (atReturn : s.pc = ret)
      (access : CallAccess scope (observedAccessEvent (instructionObservation i (env.advance tick s)))) :
      False := by
    apply outside
    apply access.1
    left
    refine ⟨0, by decide, ?_⟩
    change ret = (env.advance tick s).pc + 0#64
    have cpu := congrArg Arm64.State.pc (env.cpu tick s)
    change (env.advance tick s).pc = s.pc at cpu
    rw [BitVec.add_zero, cpu, atReturn]
  induction first generalizing b right with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl⟩
    | step _ _ _ _ _ _ => exact False.elim (atSite _ _ _ lReturn (rAccess _ List.mem_cons_self))
  | step _ _ fetched _ _ _ ih =>
    cases second with
    | nil => exact False.elim (atSite _ _ _ rReturn (lAccess _ List.mem_cons_self))
    | step _ _ fetchedB _ _ tailB =>
      cases Option.some.inj (fetched.symm.trans fetchedB)
      obtain ⟨out, events⟩ := ih tailB lReturn rReturn
        (fun event present => lAccess event (List.mem_cons_of_mem _ present))
        (fun event present => rAccess event (List.mem_cons_of_mem _ present))
      exact ⟨out, congrArg (List.cons _) events⟩

/-- Bind the scheduled Keccak baseline observations to instruction fetch and execution
on the original caller memory, preserving exterior cells in that memory. -/
theorem keccak_linked_call {base : Address} {child : Arm64.State}
    {m : Crypto.Reference.ByteList} {extent : Nat}
    (entry : MemoryEntry base child m extent (actualAuthority child.mem))
    (loaded : (Crypto.Keccak256.ARM64.program base).CodeLoaded child.mem)
    (fpcr : BitVec 32)
    (environment : (⟨child, fpcr, m, extent, entry, loaded⟩ : Invocation base).Schedule)
    (outside : ¬(callMemory base child extent).scope.protected (child.readReg64 .lr)) :
    let call : Invocation base := ⟨child, fpcr, m, extent, entry, loaded⟩
    ∃ out events, LinkedKeccak base child m out events ∧
      ∃ scheduled, call.Execution environment events scheduled ∧ events.length ≤ call.bound ∧
        (Result call scheduled.cpu ∧ scheduled.fpcr = fpcr) ∧ (∀ event ∈ events, CallAccess call.memory.scope (observedAccessEvent event)) := by
  let call : Invocation base := ⟨child, fpcr, m, extent, entry, loaded⟩
  have decoded : ∃ code, roundCode = some code :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨body, decoded⟩ := decoded
  obtain ⟨actual, separated⟩ := actual_call_entry entry
  obtain ⟨view, viewSeparated⟩ := logical_call_entry entry
  obtain ⟨events, run, returns, status, stack, resume, live, digest, frame⟩ :=
    native_call_returns decoded child m actual loaded separated
  obtain ⟨_, _, _, _, _, _, path⟩ := decoded_call_matches decoded child m actual separated
  let out := runRoundCode (callCode body m.bytes) child
  have abi : ModeledCPUABI child out := native_call_abi path run stack
  obtain ⟨scheduled, observed, retired, bound, result, access, viewTrace⟩ :=
    call_under_schedule decoded call environment
  have same : Crypto.Keccak256.ARM64.SamePublicCall child call.view m m :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have traceEq := run.observed_trace.trans
    ((call_public_trace decoded actual view same separated viewSeparated).trans viewTrace.symm)
  obtain ⟨audited, auditedEvents, auditedRun, auditedBound, auditedResult, auditedAccess⟩ :=
    Crypto.Keccak256.ARM64.keccak256.equal.referenceAndSafety call environment
  have canAccess (event : InstructionObservation) (present : event ∈ auditedEvents) :
      CallAccess call.memory.scope (observedAccessEvent event) :=
    auditedAccess event present _ (List.mem_singleton.mpr rfl)
  have ⟨_, eventsMatch⟩ := scheduled_return_unique retired.1 auditedRun.1
    result.1.returns auditedResult.1.returns outside access canAccess
  have sameEvents := traceEq.trans eventsMatch
  refine ⟨out, events, ⟨⟨body, decoded, run, returns⟩, abi, status, resume, live, digest, frame⟩,
    audited, ?_, ?_, auditedResult, ?_⟩
  · rwa [sameEvents]
  · rwa [sameEvents]
  · rwa [sameEvents]

end Discv5.Hash.ARM64
