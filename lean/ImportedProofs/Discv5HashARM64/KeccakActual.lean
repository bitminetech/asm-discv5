import ImportedProofs.Discv5HashARM64.Keccak

namespace Discv5.Hash.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Keccak256.ARM64
open Crypto.Keccak256 (wordAddress wordAddress_byte wordAddress_distance)
set_option maxRecDepth 32768
set_option maxHeartbeats 22000000
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

def actualAuthority (mem : Arm64.Memory) : Authority where
  readable p := mem.canRead p 1 = true
  writable p := mem.canWrite p 1 = true
  executable p := mem.canExec p 1 = true

theorem actual_call_entry {base : Address} {cpu : Arm64.State} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : MemoryEntry base cpu message extent (actualAuthority cpu.mem)) :
    CallEntry base cpu message ∧
      ∀ i : Fin 32, OutsideFrameWords (frameBase cpu) (cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) := by
  let memory := callMemory base cpu extent
  let m := cpu.mem
  have header (off : Nat) (fit : off + 8 ≤ 16) :
      m.canRead (memory.header.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read m memory.header entry.memory.header_valid (fun _ h => entry.memory.inputRead _ (entry.memory.header_inside h))
      off 8 fit
  have image (off : Nat) (fit : off + 8 ≤ memory.image.bytes) :
      m.canRead (base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read m memory.image entry.memory.imageValid entry.memory.imageRead
      off 8 fit
  have stack (i : Nat) (fit : i < 50) : m.canRead (wordAddress (frameBase cpu) i) 8 = true :=
    caller_region_read m memory.frame entry.memory.frameValid
      entry.memory.frameRead (8 * i) 8 (by change 8 * i + 8 ≤ 400; omega)
  have store (i : Nat) (fit : i < 50) : m.canWrite (wordAddress (frameBase cpu) i) 8 = true :=
    caller_region_write m memory.frame entry.memory.frameValid
      entry.memory.frameWrite (8 * i) 8 (by change 8 * i + 8 ≤ 400; omega)
  have out (i : Nat) (fit : i < 4) : m.canWrite (wordAddress (cpu.readReg64 .x1) i) 8 = true :=
    caller_region_write m memory.digest entry.memory.digestValid
      entry.memory.digestWrite (8 * i) 8 (by change 8 * i + 8 ≤ 32; omega)
  have external (p : Address)
      (inside : memory.input.Contains p ∨ memory.digest.Contains p ∨ memory.image.Contains p) :
      OutsideFrameWords (frameBase cpu) p := by
    have apart := entry.memory.frame_outside inside
    change 400 ≤ (p - frameBase cpu).toNat at apart
    intro n hn j hit
    rw [hit, wordAddress_distance _ (by omega)] at apart
    have := j.isLt
    omega
  refine ⟨⟨entry.pc, entry.running, entry.input, entry.memory.countFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, out⟩, ?_⟩
  · simpa [show memory.header.base = cpu.readReg64 .x0 + 8#64 from rfl] using header 0 (by decide)
  · have length := header 8 (by decide)
    change m.canRead (cpu.readReg64 .x0 + 8#64 + 8#64) 8 = true at length
    rw [BitVec.add_assoc] at length
    exact length
  · exact ⟨entry.stackAligned, stack, store⟩
  · intro start n fit
    exact caller_region_read m (memory.payload message) entry.memory.payload_valid
      (fun _ h => entry.memory.inputRead _ (entry.memory.payload_inside h)) start n fit
  · intro i fit
    exact external _ (.inl (entry.memory.payload_inside (caller_region_contains_offset _ entry.memory.payload_valid i fit)))
  · exact entry.constants
  · intro i
    have readable := image (0x5c0 + 8 * i.val) (by change 0x5c0 + 8 * i.val + 8 ≤ 0x5c0 + 8 * ROUNDS; omega)
    simpa only [wordAddress, BitVec.ofNat_add, BitVec.add_assoc] using readable
  · intro i k
    apply external _ (.inr (.inr ?_))
    rw [wordAddress_byte]
    have address : base + 0x5c0#64 + BitVec.ofNat 64 (8 * i.val + k.val) =
        base + BitVec.ofNat 64 (0x5c0 + (8 * i.val + k.val)) := by
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    apply caller_region_contains_offset _ entry.memory.imageValid
    change 0x5c0 + (8 * i.val + k.val) < 0x5c0 + 8 * ROUNDS
    have := i.isLt
    have := k.isLt
    omega
  · intro i
    exact external _ (.inr (.inl (caller_region_contains_offset _ entry.memory.digestValid i.val i.isLt)))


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
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s a b : Arm64.State}
    {left right : List InstructionObservation}
    (first : ScheduledExecution base env tick s left a) (second : ScheduledExecution base env tick s right b)
    (lReturn : a.pc = ret) (rReturn : b.pc = ret) (outside : ¬scope.protected ret)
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
    (environment : (⟨child, m, extent, actualAuthority child.mem, entry⟩ : Invocation base).Schedule)
    (outside : ¬(callMemory base child extent).scope.protected (child.readReg64 .lr)) :
    let call : Invocation base := ⟨child, m, extent, actualAuthority child.mem, entry⟩
    ∃ out events, LinkedKeccak base child m out events ∧
      ∃ scheduled, call.Execution environment events scheduled ∧ events.length ≤ call.bound ∧
        Result call scheduled ∧ (∀ event ∈ events, CallAccess call.memory.scope (observedAccessEvent event)) := by
  let call : Invocation base := ⟨child, m, extent, actualAuthority child.mem, entry⟩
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
    result.returns auditedResult.returns outside access canAccess
  have sameEvents := traceEq.trans eventsMatch
  refine ⟨out, events, ⟨⟨body, decoded, run, returns⟩, abi, status, resume, live, digest, frame⟩,
    audited, ?_, ?_, auditedResult, ?_⟩
  · rwa [sameEvents]
  · rwa [sameEvents]
  · rwa [sameEvents]

end Discv5.Hash.ARM64
