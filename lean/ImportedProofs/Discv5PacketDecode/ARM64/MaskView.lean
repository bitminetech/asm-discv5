import ImportedProofs.Discv5PacketDecode.ARM64.CtrLinked
import ImportedProofs.Discv5SendWhoareyouARM64.CTRView
import ImportedProofs.Discv5SendWhoareyouARM64.CTRSchedule

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.AES128CTR.ARM64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Linked
open Crypto.Reference (aes128CtrRequired)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.SendWhoareyou.ARM64 (borrowMemory borrow_read8 borrow_read64 borrow_readable borrow_writable
  borrow_code borrow_permissions routineSize literalSize schedule_until_unique)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

noncomputable def maskView (base : Addr) (s : State) : State :=
  {s with mem := borrowMemory (wrapperScope base s 520 520) s.mem}

theorem MaskEntry.view {base : Addr} {s : State} {packet : ByteArray} {nodeId : NodeId}
    {iv : Block} (entry : MaskEntry base s packet nodeId iv) : MaskEntry base (maskView base s) packet nodeId iv := by
  let scope := wrapperScope base s 520 520
  let u := maskView base s
  have reads (p : Addr) : u.mem.read64 p = s.mem.read64 p := borrow_read64 scope s.mem p
  have readByte (p : Addr) : u.mem.read8 p = s.mem.read8 p := borrow_read8 scope s.mem p
  have r := entry.regions
  refine ⟨entry.pc, entry.live, ?_, ?_, ?_, ?_, ?_, fun i => (readByte _).trans (entry.key i),
    fun i => (readByte _).trans (entry.counter i)⟩
  · intro routine
    let p := routine.program base
    have loaded := entry.code routine
    apply borrow_code scope s.mem p loaded
    intro i hi
    have limit := (codeLoaded_iff.mp loaded).2.1
    change (routine.address base).toNat + (routine.program base).code.length ≤ 2^64 at limit
    change i < (routine.program base).code.length at hi
    rw [routineSize] at limit hi
    exact .inl (.inr (.inr (.inr (.inl ⟨routine,
      caller_region_contains_offset ⟨routine.address base, 4 * routine.bytes.length⟩ limit i hi⟩))))
  · let p := literalProgram base
    have loaded := entry.literals
    apply borrow_code scope s.mem p loaded
    intro i hi
    have limit := (codeLoaded_iff.mp loaded).2.1
    change (literalAddress base).toNat + (literalProgram base).code.length ≤ 2^64 at limit
    change i < (literalProgram base).code.length at hi
    rw [literalSize] at limit hi
    exact .inl (.inr (.inr (.inr (.inr
      (caller_region_contains_offset ⟨literalAddress base, Crypto.AES128CTR.ARM64.literals.size⟩ limit i hi)))))
  · refine ⟨r.available, r.aligned, r.inputValid, r.outputValid, r.keyValid, r.counterValid,
      ?_, ?_, ?_, r.stackInput, r.stackOutput, r.stackKey, r.stackCounter, r.outputInput,
      r.outputCounter, r.outputKey, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [maskView, wrapperPayloadOffset, borrow_read64] using r.inputHeader
    · simpa only [maskView, wrapperPayloadOffset, inputCount, borrow_read64] using r.inputLength
    · simpa only [maskView, outputCapacity, borrow_read64] using r.capacity
    · exact fun p h => (borrow_readable scope _ _ (.inr (.inl h))).trans (r.stackRead p h)
    · exact fun p h => (borrow_writable scope _ _ (.inl h)).trans (r.stackWrite p h)
    · exact fun p h => (borrow_readable scope _ _ (.inl (.inl h))).trans (r.keyRead p h)
    · exact fun p h => (borrow_readable scope _ _ (.inl (.inr (.inl h)))).trans (r.counterRead p h)
    · exact fun p h => (borrow_readable scope _ _ (.inl (.inr (.inr (.inl h))))).trans (r.inputRead p h)
    · exact fun p h => (borrow_readable scope _ _ (.inr (.inr h))).trans (r.outputRead p h)
    · exact fun p h => (borrow_writable scope _ _ (.inr h)).trans (r.outputWrite p h)
  · exact ⟨(reads _).trans entry.input.size, (reads _).trans entry.input.offset,
      (reads _).trans entry.input.count, fun i => (readByte _).trans (entry.input.bytes i)⟩
  · exact (reads _).trans entry.capacity

noncomputable def MaskEntry.invocation {base : Addr} {s : State} {packet : ByteArray} {nodeId : NodeId}
    {iv : Block} (entry : MaskEntry base s packet nodeId iv) : WrapperInvocation base where
  cpu := maskView base s
  key := EthLibPacket.Networking.Discv5.maskingKey nodeId
  counter := iv
  input := maskInputList packet
  inputExtent := 520
  outputExtent := 520
  regions := entry.view.regions
  outputHeader := by decide
  inputLayout := mask_input_wf packet
  inputSize := by change 520 ≤ 520; exact Nat.le_refl 520
  inputEncoding := entry.view.input
  keyEncoding := entry.view.key
  counterEncoding := entry.view.counter
  pc := entry.view.pc
  live := entry.view.live
  code := entry.view.code
  literals := entry.view.literals
  permissions := borrow_permissions _ _

private def stationary (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance := fun _ s => s
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu := fun _ _ => rfl
  cells := fun _ _ _ _ _ => rfl
  accesses := fun _ _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private def allMemory : BorrowScope := ⟨fun _ => True, fun _ => True⟩

private theorem allowsAll (m : Memory) : ScopedPermissions allMemory m :=
  ⟨fun _ _ => .inl trivial, fun _ _ => .inl trivial, fun _ _ => trivial⟩

theorem MaskEntry.actual_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteArray} {nodeId : NodeId} {iv : Block} (entry : MaskEntry ctr s packet nodeId iv)
    (returnOutside : ∀ r : CtrRoutine, (r.program ctr).fetch (s.readReg64 .lr) = none) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (executeCtrSuccess s) ∧
      NativeReturn s (executeCtrSuccess s) ∧
      (∀ e ∈ events, CallAccess (wrapperScope ctr s 520 520) (observedAccessEvent e)) ∧
      events = wrapperSuccessEvents s ∧ events.length ≤ wrapperSuccessBudget ((maskInputList packet).bytes.size) ∧
      (executeCtrSuccess s).readReg64 .x0 = 0#64 ∧
      Crypto.HMACSHA256.EncodedByteList (executeCtrSuccess s).mem (s.readReg64 .x3)
        (maskOutputList packet nodeId iv) ∧
      (∀ p, ¬(wrapperStackRegion s).Contains p → ¬(wrapperWritten s).Contains p →
        (executeCtrSuccess s).mem.cells p = s.mem.cells p) := by
  have fit : (maskInputList packet).bytes.size ≤ 496 := (mask_input_wf packet).2.2.2
  have room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat := by
    rw [entry.count, entry.capacity]
    change 24 + (maskInputList packet).bytes.size ≤ 520
    omega
  let v := maskView ctr s
  have samePublic : WrapperPublic s v := ⟨⟨rfl, rfl, fun _ _ => rfl⟩,
    (borrow_read64 _ _ _).symm, (borrow_read64 _ _ _).symm, (borrow_read64 _ _ _).symm⟩
  have traceEq : wrapperSuccessEvents s = wrapperSuccessEvents v :=
    wrapper_success_public_of_regions entry.regions entry.view.regions _ _ samePublic entry.pc room
      entry.key entry.view.key entry.live entry.view.live entry.code entry.view.code entry.literals entry.view.literals
  obtain ⟨events, native, abi, _, trace, bound, status, encoding, frame⟩ :=
    entry.linked (base := base) (copy := copy) (loadBE := loadBE) (calls := calls) (allowsAll s.mem)
  let call := entry.invocation
  have enough : ¬ call.capacity < aes128CtrRequired call.input := by
    have capacity : call.capacity = 520 := congrArg BitVec.toNat entry.view.capacity
    rw [capacity]
    change ¬ 520 < 24 + (maskInputList packet).bytes.size
    omega
  let env := stationary call.scope
  obtain ⟨out, observed, checked, _, result, granted⟩ :=
    aes128_ctr.equal.referenceAndSafety call env
  obtain ⟨serial, scheduled, _, canonical, _⟩ := wrapper_scheduled call env
  change CtrSchedule ctr env 0 v (if call.capacity < aes128CtrRequired call.input
    then wrapperRejectionEvents v else wrapperSuccessEvents v) serial at scheduled
  rw [if_neg enough] at scheduled
  have ⟨stream, _⟩ := schedule_until_unique checked scheduled result.abi.pc canonical.abi.pc returnOutside
  have authorized (e : InstructionObservation) (seen : e ∈ events) :
      CallAccess (wrapperScope ctr s 520 520) (observedAccessEvent e) := by
    apply granted e _ _ (List.mem_singleton.mpr rfl)
    rwa [stream, ← traceEq, ← trace]
  exact ⟨events, native, abi, authorized, trace, bound, status, encoding, frame⟩

end Discv5.PacketDecode.ARM64
