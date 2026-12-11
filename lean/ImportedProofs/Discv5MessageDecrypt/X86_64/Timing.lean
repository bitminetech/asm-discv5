import ImportedProofs.Discv5MessageDecrypt.X86_64.PairOpen

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.AES128GCMAE.X86_64 (wrapperOutputCapacity)
open Crypto.AES128GCMAD.X86_64 (SamePublic)

abbrev PublicEvent := Val × Nat × List Crypto.ARM64.Imported.DataAccess

def observation (e : Event) : PublicEvent := (e.1, e.2.1.len, e.2.2)

/-- Addresses, common continuation, and input lengths visible to the caller and scheduler. -/
structure PublicInput (s t : Cpu) (packetA packetB : ByteList) (hdrA hdrB : Header) : Prop where
  headerPointer : s.regs.rdi = t.regs.rdi
  keyPointer : s.regs.rsi = t.regs.rsi
  packetPointer : s.regs.rdx = t.regs.rdx
  outputPointer : s.regs.rcx = t.regs.rcx
  stack : s.regs.rsp = t.regs.rsp
  link : s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp
  offset : packetA.offset = packetB.offset
  packetCount : packetA.bytes.size = packetB.bytes.size
  headerCount : hdrA.associated.size = hdrB.associated.size

theorem PublicInput.sealedCount {s t packetA packetB hdrA hdrB}
    (same : PublicInput s t packetA packetB hdrA hdrB) :
    (sealed packetA.bytes hdrA).size = (sealed packetB.bytes hdrB).size := by
  simp only [sealed, ByteArray.size_extract, same.packetCount, same.headerCount]

theorem PublicInput.wrapperStack {s t packetA packetB hdrA hdrB}
    (same : PublicInput s t packetA packetB hdrA hdrB) :
    wrapperStack s = wrapperStack t :=
  congrArg (fun x => Crypto.HMACSHA256.stackRegion x 2912) same.stack

theorem PublicInput.privateStack {s t packetA packetB hdrA hdrB}
    (same : PublicInput s t packetA packetB hdrA hdrB) :
    privateStack s = privateStack t :=
  congrArg (· - 1368#64) same.stack

private theorem copy_public {s t left right : Cpu} {base copy : Val} {packetA packetB hdrA hdrB}
    (same : PublicInput s t packetA packetB hdrA hdrB)
    (a : CopyPrepared s left base copy packetA hdrA) (b : CopyPrepared t right base copy packetB hdrB) :
    Discv5.Copy.X86_64.PublicEq left right := by
  refine ⟨a.pc.trans b.pc.symm, ?_, ?_, BitVec.eq_of_toNat_eq (a.size.trans (same.sealedCount.trans b.size.symm)),
    a.sp.trans ((congrArg (·.base) (congrArg (fun r => Crypto.HMACSHA256.regionSlice r 1536 8)
      same.wrapperStack)).trans b.sp.symm), a.link.trans b.link.symm⟩
  · rw [a.destination, b.destination]
    simp only [copyDestination, Crypto.HMACSHA256.regionSlice, same.wrapperStack]
  · rw [a.source, b.source]
    simp only [copySource, Crypto.HMACSHA256.regionSlice, packetBuffer,
      same.packetPointer, same.offset, same.headerCount]

private theorem open_public {s t cpuA cpuB : Cpu} {base gcm : Val} {packetA packetB hdrA hdrB keyA keyB cap}
    (same : PublicInput s t packetA packetB hdrA hdrB)
    (a : OpenPrepared s cpuA base gcm packetA hdrA) (b : OpenPrepared t cpuB base gcm packetB hdrB)
    (entryA : OpenEntry gcm cpuA packetA.bytes hdrA keyA cap) (entryB : OpenEntry gcm cpuB packetB.bytes hdrB keyB cap)
    (outcome : entryA.invocation.reference.1 = 0 ↔ entryB.invocation.reference.1 = 0) :
    SamePublic entryA.invocation entryB.invocation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, outcome⟩
  · intro r member
    rw [entryA.stateAgreement, entryB.stateAgreement]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a.keyArg.trans (same.keyPointer.trans b.keyArg.symm)
    · exact a.nonceArg.trans ((congrArg (· + 16#64) same.headerPointer).trans b.nonceArg.symm)
    · exact a.sealedArg.trans (same.privateStack.trans b.sealedArg.symm)
    · exact a.aadArg.trans ((congrArg (· + 528#64) same.headerPointer).trans b.aadArg.symm)
    · exact a.outputArg.trans (same.outputPointer.trans b.outputArg.symm)
    · rw [a.stack, b.stack, childReturn, childReturn, same.wrapperStack]
  · rw [entryA.stateAgreement, entryB.stateAgreement, a.link, b.link]
  · rw [entryA.stateAgreement, entryB.stateAgreement]
    exact BitVec.eq_of_toNat_eq (entryA.capacityAgreement.trans entryB.capacityAgreement.symm)
  · rw [entryA.sealedAgreement, entryB.sealedAgreement]
    exact same.sealedCount
  · rw [entryA.sealedAgreement, entryB.sealedAgreement]
    rfl
  · rw [entryA.associatedAgreement, entryB.associatedAgreement]
    exact same.headerCount
  · rw [entryA.associatedAgreement, entryB.associatedAgreement]
    rfl

private theorem raw_status {s t packetA packetB hdrA hdrB keyA keyB cap}
    (same : PublicInput s t packetA packetB hdrA hdrB)
    (enoughA : 17 ≤ (sealed packetA.bytes hdrA).size) (enoughB : 17 ≤ (sealed packetB.bytes hdrB).size)
    (outcome : (gcmAD keyA hdrA.nonce (sealedList packetA.bytes hdrA) (associatedList hdrA) cap).1 = 0 ↔
      (gcmAD keyB hdrB.nonce (sealedList packetB.bytes hdrB) (associatedList hdrB) cap).1 = 0) :
    (gcmAD keyA hdrA.nonce (sealedList packetA.bytes hdrA) (associatedList hdrA) cap).1 =
      (gcmAD keyB hdrB.nonce (sealedList packetB.bytes hdrB) (associatedList hdrB) cap).1 := by
  have tagA : ¬ (sealed packetA.bytes hdrA).size < 16 := by omega
  have tagB : ¬ (sealed packetB.bytes hdrB).size < 16 := by omega
  simp only [gcmAD, sealedList, associatedList, if_neg tagA, if_neg tagB] at outcome ⊢
  rw [same.sealedCount] at outcome ⊢
  split
  · rfl
  · split <;> split <;> simp_all

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

theorem timing_serial {base copy gcm : Val} {wc wg : UInt32} {aa ab : Authority} {s t : Cpu}
    {packetA packetB hdrA hdrB keyA keyB cap}
    (a : Entry base copy gcm wc wg aa s packetA hdrA keyA cap)
    (b : Entry base copy gcm wc wg ab t packetB hdrB keyB cap)
    (same : PublicInput s t packetA packetB hdrA hdrB)
    (success : (openMessage packetA.bytes hdrA keyA cap).1 = 0 ↔ (openMessage packetB.bytes hdrB keyB cap).1 = 0) :
    ∃ eventsA eventsB outA outB,
      LinkedReplay (fullFamily base copy gcm wc wg) aa s eventsA outA ∧
      LinkedReplay (fullFamily base copy gcm wc wg) ab t eventsB outB ∧
      eventsA.map observation = eventsB.map observation ∧
      Returned s outA ∧ Returned t outB := by
  obtain ⟨prefixA, priorA, guardA, traceA, fieldsA⟩ := replay_prefix a
  obtain ⟨prefixB, priorB, guardB, traceB, fieldsB⟩ := replay_prefix b
  have first : prefixA = prefixB := by
    rw [prefix_trace a traceA fieldsA, prefix_trace b traceB fieldsB,
      same.stack, same.headerPointer, same.packetPointer, same.sealedCount]
  by_cases short : (sealed packetA.bytes hdrA).size < 17
  · obtain ⟨ea, oa, runA, resultA, exactA⟩ := finish_short a priorA guardA short
    obtain ⟨eb, ob, runB, resultB, exactB⟩ := finish_short b priorB guardB (same.sealedCount ▸ short)
    refine ⟨ea, eb, oa, ob, runA, runB, ?_, resultA.abi, resultB.abi⟩
    rw [exactA, exactB, first, same.privateStack]
  have enoughA := Nat.le_of_not_lt short
  have enoughB := same.sealedCount ▸ enoughA
  obtain ⟨prepA, copyA, callA, copyReadyA, actualA, preparationA⟩ := prepare_copy_call a priorA guardA enoughA
  obtain ⟨prepB, copyB, callB, copyReadyB, actualB, preparationB⟩ := prepare_copy_call b priorB guardB enoughB
  have samePrep : prepA = prepB := by rw [preparationA, preparationB, same.privateStack, same.packetPointer]
  have initA := priorA.append callA
  have initB := priorB.append callB
  obtain ⟨readyA, cpuA, stageA, gcmReadyA, copyEventsA, finA, obsA, copiedA, projectionA, _, stageExactA⟩ :=
    prepare_gcm_call a initA guardA copyReadyA actualA
  obtain ⟨readyB, cpuB, stageB, gcmReadyB, copyEventsB, finB, obsB, copiedB, projectionB, _, stageExactB⟩ :=
    prepare_gcm_call b initB guardB copyReadyB actualB
  obtain ⟨copyEntryA, _⟩ := derive_copy_entry a initA copyReadyA
  obtain ⟨copyEntryB, _⟩ := derive_copy_entry b initB copyReadyB
  have observations := _root_.X86_64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _
    copyEntryA copyEntryB (copy_public same copyReadyA copyReadyB) copiedA copiedB
  have sameStaged : readyA.map observation = readyB.map observation := by
    rw [stageExactA, stageExactB, same.privateStack]
    simp only [List.map_append]
    rw [show copyEventsA.map observation = _ from projectionA,
      show copyEventsB.map observation = _ from projectionB, observations.1]
  let prefixRunA := (wrap_run (copy := copy) (gcm := gcm) initA).append stageA
  let prefixRunB := (wrap_run (copy := copy) (gcm := gcm) initB).append stageB
  obtain ⟨entryA, maskA⟩ := open_entry a prefixRunA gcmReadyA
  obtain ⟨entryB, maskB⟩ := open_entry b prefixRunB gcmReadyB
  have outcome := call_success_public a.matching b.matching enoughA enoughB success
  have entryOutcome : entryA.invocation.reference.1 = 0 ↔ entryB.invocation.reference.1 = 0 := by
    rw [entryA.reference, entryB.reference]
    exact outcome
  obtain ⟨childEvents, retA, retB, openA, openB, resultA, resultB, frameA, frameB⟩ :=
    borrow_child_pair (base := base) (wc := wc) (wg := wg) entryA entryB maskA maskB
      (open_public same gcmReadyA gcmReadyB entryA entryB entryOutcome)
  obtain ⟨ea, oa, runA, finalA, traceA⟩ :=
    finish_open_after a enoughA prefixRunA gcmReadyA entryA openA resultA frameA
  obtain ⟨eb, ob, runB, finalB, traceB⟩ :=
    finish_open_after b enoughB prefixRunB gcmReadyB entryB openB resultB frameB
  have status : retA.regs.get .rax = retB.regs.get .rax := by
    rw [resultA.status, resultB.status, entryA.reference, entryB.reference, raw_status same enoughA enoughB outcome]
  refine ⟨ea, eb, oa, ob, runA, runB, ?_, finalA.abi, finalB.abi⟩
  rw [traceA, traceB, first, samePrep, same.privateStack, status]
  simp only [List.map_append]
  rw [sameStaged]

theorem timing_scheduled {base copy gcm : Val} {wc wg : UInt32} {aa ab : Authority} {s t : Cpu}
    {packetA packetB hdrA hdrB keyA keyB cap}
    (a : Entry base copy gcm wc wg aa s packetA hdrA keyA cap)
    (b : Entry base copy gcm wc wg ab t packetB hdrB keyB cap)
    (same : PublicInput s t packetA packetB hdrA hdrB)
    (success : (openMessage packetA.bytes hdrA keyA cap).1 = 0 ↔ (openMessage packetB.bytes hdrB keyB cap).1 = 0)
    (envA : Environment (parentScope base copy gcm s packetA cap))
    (envB : Environment (parentScope base copy gcm t packetB cap))
    (tickA tickB : Nat) :
    ∃ eventsA eventsB outA outB,
      LinkedSchedule (fullFamily base copy gcm wc wg) aa envA tickA s eventsA outA ∧
      LinkedSchedule (fullFamily base copy gcm wc wg) ab envB tickB t eventsB outB ∧
      eventsA.map observation = eventsB.map observation ∧ Returned s outA ∧ Returned t outB := by
  obtain ⟨eventsA, eventsB, oa, ob, runA, runB, observed, abiA, abiB⟩ := timing_serial a b same success
  obtain ⟨ma, scheduledA, _⟩ := runA.scheduled envA a.scopeRights (images_protected a) tickA s.mem (fun _ _ => rfl)
  obtain ⟨mb, scheduledB, _⟩ := runB.scheduled envB b.scopeRights (images_protected b) tickB t.mem (fun _ _ => rfl)
  have actualA : LinkedSchedule (fullFamily base copy gcm wc wg) aa envA tickA s eventsA {oa with mem := ma} :=
    Eq.mp (congrArg (fun initial => LinkedSchedule (fullFamily base copy gcm wc wg) aa envA tickA
      initial eventsA {oa with mem := ma}) (show {s with mem := s.mem} = s by cases s; rfl)) scheduledA
  have actualB : LinkedSchedule (fullFamily base copy gcm wc wg) ab envB tickB t eventsB {ob with mem := mb} :=
    Eq.mp (congrArg (fun initial => LinkedSchedule (fullFamily base copy gcm wc wg) ab envB tickB
      initial eventsB {ob with mem := mb}) (show {t with mem := t.mem} = t by cases t; rfl)) scheduledB
  exact ⟨eventsA, eventsB, _, _, actualA, actualB, observed,
    ⟨abiA.pc, abiA.stack, abiA.live, abiA.saved⟩, ⟨abiB.pc, abiB.stack, abiB.live, abiB.saved⟩⟩

end Discv5.MessageDecrypt.X86_64
