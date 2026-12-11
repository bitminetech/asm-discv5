import ImportedProofs.Discv5SendWhoareyouARM64.CTRView
import ImportedProofs.Discv5SendWhoareyouARM64.CTRSchedule

namespace Discv5.SendWhoareyou.ARM64

open Crypto.AES128CTR.ARM64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference (aes128CtrRequired aes128CtrXor_size)
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)

set_option maxRecDepth 8192

def MaskEntry.outputCapacity {base : BitVec 64} (entry : MaskEntry base) : Nat :=
  (Crypto.AES128CTR.ARM64.outputCapacity entry.cpu).toNat

structure MaskPrepared {base : BitVec 64} (entry : MaskEntry base) (challenge : Challenge) : Prop where
  key : entry.key = maskingKey challenge.peer
  counter : entry.counter = challenge.iv
  input : entry.input = Challenge.inputList challenge
  capacity : entry.outputCapacity = 72

private theorem viewPublic {base : BitVec 64} (entry : MaskEntry base) : WrapperPublic entry.cpu entry.view :=
  ⟨⟨rfl, rfl, fun _ _ => rfl⟩, (borrow_read64 _ _ _).symm,
    (borrow_read64 _ _ _).symm, (borrow_read64 _ _ _).symm⟩

private theorem count {base : BitVec 64} {entry : MaskEntry base} {challenge : Challenge}
    (ready : MaskPrepared entry challenge) : inputCount entry.cpu = 47#64 := by
  change entry.cpu.mem.read64 (entry.cpu.readReg64 .x2 + 16#64) = _
  rw [entry.inputEncoding.count, ready.input]
  change BitVec.ofNat 64 challenge.headerBytes.toArray.size = _
  rw [List.size_toArray, header_size]

private theorem bytes {base : BitVec 64} (entry : MaskEntry base) : ∀ i (within : i < entry.input.bytes.size),
    entry.cpu.mem.read8 (atByte (wrapperSource entry.cpu).base i) = entry.input.bytes[i].toBitVec := by
  intro i within
  have offset : wrapperPayloadOffset entry.cpu = BitVec.ofNat 64 entry.input.offset := entry.inputEncoding.offset
  have data := entry.inputEncoding.bytes ⟨i, within⟩
  rw [getElem!_pos entry.input.bytes i within] at data
  unfold atByte
  change entry.cpu.mem.read8 (entry.cpu.readReg64 .x2 + wrapperPayloadOffset entry.cpu + BitVec.ofNat 64 i) = _
  rw [offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact data

private def unrestricted : BorrowScope := ⟨fun _ => True, fun _ => True⟩

private theorem unrestrictedPermissions (mem : Arm64.Memory) : ScopedPermissions unrestricted mem :=
  ⟨fun _ _ => .inl trivial, fun _ _ => .inl trivial, fun _ _ => trivial⟩

private theorem viewAccesses {base : BitVec 64} {entry : MaskEntry base} {challenge : Challenge}
    (ready : MaskPrepared entry challenge) (env : BorrowEnvironment entry.scope (fun _ => True)) :
    ∀ event ∈ wrapperSuccessEvents entry.view, CallAccess entry.scope (observedAccessEvent event) := by
  have prepared : MaskCall entry.invocation challenge := ⟨ready.key, ready.counter, ready.input,
    (congrArg BitVec.toNat (viewPublic entry).capacity).symm.trans ready.capacity⟩
  have short : ¬ entry.invocation.capacity < aes128CtrRequired entry.invocation.input := by
    rw [prepared.capacity, prepared.input]
    unfold aes128CtrRequired
    change ¬ 72 < 24 + challenge.headerBytes.toArray.size
    rw [List.size_toArray, header_size]
    decide
  obtain ⟨out, events, ran, _, result, access, _, _⟩ := prepared.run env
  obtain ⟨canonicalOut, scheduled, _, canonicalResult, _⟩ := wrapper_scheduled entry.invocation env
  change CtrSchedule base env 0 entry.view (if entry.invocation.capacity < aes128CtrRequired entry.invocation.input then
    wrapperRejectionEvents entry.view else wrapperSuccessEvents entry.view) canonicalOut at scheduled
  rw [if_neg short] at scheduled
  obtain ⟨rfl, _⟩ := schedule_until_unique ran scheduled result.abi.pc canonicalResult.abi.pc entry.returnOutside
  exact access

private theorem MaskPrepared.actual_serial {base : BitVec 64} {entry : MaskEntry base} {challenge : Challenge}
    (ready : MaskPrepared entry challenge) (env : BorrowEnvironment entry.scope (fun _ => True)) (tick : Nat) :
    ∃ serial out events, CtrNativeRun base entry.cpu events serial ∧
      CtrSchedule base env tick entry.cpu events out ∧
      NativeReturn entry.cpu serial ∧ CPUProjection serial = CPUProjection out ∧
      SameCellsOn entry.scope.protected serial.mem out.mem ∧
      events.length ≤ wrapperSuccessBudget 47 ∧
      (∀ event ∈ events, CallAccess entry.scope (observedAccessEvent event)) ∧
      serial.readReg64 .x0 = 0#64 ∧
      EncodedByteList serial.mem (entry.cpu.readReg64 .x3) (Challenge.outputList challenge) ∧
      (∀ p, ¬(wrapperStackRegion entry.cpu).Contains p → ¬(wrapperWritten entry.cpu).Contains p →
        serial.mem.cells p = entry.cpu.mem.cells p) ∧ events = wrapperSuccessEvents entry.cpu := by
  have room : 24 + (inputCount entry.cpu).toNat ≤ (Crypto.AES128CTR.ARM64.outputCapacity entry.cpu).toNat := by
    rw [count ready]
    change 24 + 47 ≤ entry.outputCapacity
    rw [ready.capacity]
    decide
  have size : entry.input.bytes.size = (inputCount entry.cpu).toNat := by
    rw [ready.input, count ready]
    change challenge.headerBytes.toArray.size = 47
    rw [List.size_toArray, header_size]
  obtain ⟨events, native, trace, bound, status, capacity, offset, length, payload, frame⟩ :=
    wrapper_success_of_regions base entry.cpu entry.regions entry.key entry.counter entry.input.bytes room
      entry.keyEncoding size (bytes entry) entry.counterEncoding entry.pc entry.live entry.code entry.literals
      (unrestrictedPermissions entry.cpu.mem)
  have publicTrace : wrapperSuccessEvents entry.cpu = wrapperSuccessEvents entry.view :=
    wrapper_success_public_of_regions entry.regions entry.invocation.regions entry.key entry.key (viewPublic entry)
      entry.pc room entry.keyEncoding entry.invocation.keyEncoding entry.live entry.live entry.code entry.invocation.code
      entry.literals entry.invocation.literals
  have access (event) (present : event ∈ events) : CallAccess entry.scope (observedAccessEvent event) :=
    viewAccesses ready env event (by rwa [← publicTrace, ← trace])
  obtain ⟨out, scheduled, cpu, sameCells⟩ := schedule_of_accesses native.run env access tick entry.cpu rfl (fun _ _ => rfl)
  rw [count ready] at bound length
  refine ⟨_, out, events, native.run, scheduled, native.returns, cpu, sameCells, bound, access,
    status, ⟨?_, offset, ?_, ?_⟩, frame, trace⟩
  · change _ = 72#64
    rw [capacity]
    apply BitVec.eq_of_toNat_eq
    exact ready.capacity
  · change _ = BitVec.ofNat 64 challenge.maskedHeader.size
    rw [length]
    apply BitVec.eq_of_toNat_eq
    change 47 = challenge.maskedHeader.size % 2^64
    unfold Challenge.maskedHeader
    rw [aes128CtrXor_size]
    change 47 = challenge.headerBytes.toArray.size % 2^64
    rw [List.size_toArray, header_size]
  · intro i
    have hi : i.val < entry.input.bytes.size := by
      rw [ready.input]
      have h := i.isLt
      change i.val < challenge.maskedHeader.size at h
      unfold Challenge.maskedHeader at h
      rwa [aes128CtrXor_size] at h
    let computed := Crypto.Reference.aes128CtrXor (Crypto.Reference.aes128Expand entry.key)
      entry.counter entry.input.bytes .full
    have same : computed = challenge.maskedHeader := by
      unfold computed Challenge.maskedHeader
      rw [ready.input, ready.key, ready.counter]
      rfl
    have bounded : i.val < computed.size := by rw [aes128CtrXor_size]; exact hi
    have data := payload i.val hi
    change _ = (computed[i.val]'bounded).toBitVec at data
    rw [← getElem!_pos computed i.val bounded, same] at data
    simpa only [Challenge.outputList, wrapperTarget, atByte, BitVec.ofNat_add, BitVec.add_assoc] using data

theorem MaskPrepared.actual {base : BitVec 64} {entry : MaskEntry base} {challenge : Challenge}
    (ready : MaskPrepared entry challenge) (env : BorrowEnvironment entry.scope (fun _ => True)) (tick : Nat) :
    ∃ serial out events, CtrNativeRun base entry.cpu events serial ∧
      CtrSchedule base env tick entry.cpu events out ∧ NativeReturn entry.cpu out ∧
      events.length ≤ wrapperSuccessBudget 47 ∧
      (∀ event ∈ events, CallAccess entry.scope (observedAccessEvent event)) ∧
      out.readReg64 .x0 = 0#64 ∧
      EncodedByteList out.mem (entry.cpu.readReg64 .x3) (Challenge.outputList challenge) ∧
      (∀ p, entry.scope.protected p → ¬(wrapperStackRegion entry.cpu).Contains p →
        ¬(wrapperWritten entry.cpu).Contains p → out.mem.cells p = entry.cpu.mem.cells p) := by
  obtain ⟨serial, out, events, native, scheduled, returns, cpu, cells, budget, access, status, encoded, frame, _⟩ :=
    ready.actual_serial env tick
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun t : Arm64.State => t.readReg64 r) cpu).symm
  have pc := (congrArg Arm64.State.pc cpu).symm
  have stack := (congrArg Arm64.State.sp cpu).symm
  have live := (congrArg Arm64.State.status cpu).symm
  have abi : NativeReturn entry.cpu out := ⟨pc.trans returns.pc, stack.trans returns.stack,
    live.trans returns.running, fun i => (reg _).trans (returns.saved i)⟩
  refine ⟨serial, out, events, native, scheduled, abi, budget, access, (reg _).trans status, ?_, ?_⟩
  · apply encoded.preserved
    · have inputWF := input_layout challenge
      change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 72 ∧ challenge.maskedHeader.size ≤ 72 - 24
      unfold Challenge.maskedHeader
      rw [aes128CtrXor_size]
      exact inputWF
    · exact Nat.le_refl 72
    · exact entry.regions.outputValid
    · intro p held
      exact (cells p (.inr (.inr held))).symm
  · intro p held outsideStack outsideOutput
    exact (cells p held).symm.trans (frame p outsideStack outsideOutput)

private def stationary (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance := fun _ s => s
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu := fun _ _ => rfl
  cells := fun _ _ _ _ _ => rfl
  accesses := fun _ _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem MaskPrepared.serial {base : BitVec 64} {entry : MaskEntry base} {challenge : Challenge}
    (ready : MaskPrepared entry challenge) :
    ∃ out events, CtrNativeRun base entry.cpu events out ∧ NativeReturn entry.cpu out ∧
      events.length ≤ wrapperSuccessBudget 47 ∧
      (∀ event ∈ events, CallAccess entry.scope (observedAccessEvent event)) ∧
      out.readReg64 .x0 = 0#64 ∧
      EncodedByteList out.mem (entry.cpu.readReg64 .x3) (Challenge.outputList challenge) ∧
      (∀ p, ¬(wrapperStackRegion entry.cpu).Contains p → ¬(wrapperWritten entry.cpu).Contains p →
        out.mem.cells p = entry.cpu.mem.cells p) := by
  obtain ⟨serial, _, events, ran, _, abi, _, _, budget, granted, status, encoding, frame, _⟩ :=
    ready.actual_serial (stationary entry.scope) 0
  exact ⟨serial, events, ran, abi, budget, granted, status, encoding, frame⟩

theorem MaskPrepared.public_events {base : BitVec 64} {first second : MaskEntry base}
    {left right : Challenge} (a : MaskPrepared first left) (b : MaskPrepared second right)
    (regs : PublicRegisters [0#5, 1#5, 2#5, 3#5, 30#5] first.cpu second.cpu) :
    wrapperSuccessEvents first.cpu = wrapperSuccessEvents second.cpu := by
  have cap : outputCapacity first.cpu = outputCapacity second.cpu := by
    apply BitVec.eq_of_toNat_eq
    exact a.capacity.trans b.capacity.symm
  have offset : first.cpu.mem.read64 (first.cpu.readReg64 .x2 + 8#64) =
      second.cpu.mem.read64 (second.cpu.readReg64 .x2 + 8#64) := by
    rw [first.inputEncoding.offset, second.inputEncoding.offset, a.input, b.input]
    rfl
  have publicArgs : WrapperPublic first.cpu second.cpu :=
    ⟨regs, (count a).trans (count b).symm, cap, offset⟩
  have room : 24 + (inputCount first.cpu).toNat ≤ (outputCapacity first.cpu).toNat := by
    rw [count a]
    change 24 + 47 ≤ first.outputCapacity
    rw [a.capacity]
    decide
  exact wrapper_success_public_of_regions first.regions second.regions first.key second.key
    publicArgs first.pc room first.keyEncoding second.keyEncoding first.live second.live
    first.code second.code first.literals second.literals

theorem MaskPrepared.canonical_events {base : BitVec 64} {entry : MaskEntry base} {challenge : Challenge}
    (ready : MaskPrepared entry challenge) :
    ∃ out, CtrNativeRun base entry.cpu (wrapperSuccessEvents entry.cpu) out ∧
      out.pc = entry.cpu.readReg64 .lr := by
  obtain ⟨serial, _, events, ran, _, abi, _, _, _, _, _, _, _, eq⟩ :=
    ready.actual_serial (stationary entry.scope) 0
  exact ⟨serial, eq ▸ ran, abi.pc⟩

end Discv5.SendWhoareyou.ARM64
