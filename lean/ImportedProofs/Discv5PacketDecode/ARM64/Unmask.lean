import ImportedProofs.Discv5PacketDecode.ARM64.CtrRegions
import ImportedProofs.Discv5PacketDecode.ARM64.IV

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.AES128CTR.ARM64
open Crypto.Baseline (Region CallAccess)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Discv5.SendWhoareyou.ARM64 (routineSize)
open EthLibPacket.Cryptography.Aes (Block)
open EthLibPacket.Networking.Discv5 (Authdata NodeId maskingKey mask)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem Entry.ctr_key {base copy ctr loadBE : Addr} {calls : CallWords}
    {s v : State} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId) (args : CtrArguments base s v packet)
    (frame : ∀ p, ¬(maskedTarget s packet).Contains p → v.mem.cells p = (maskMemory s packet).cells p)
    (i : Fin 16) :
    v.mem.read8 (atByte (v.readReg64 .x0) i.val) = (maskingKey nodeId)[i].toBitVec := by
  let p := s.readReg64 .x1 + BitVec.ofNat 64 i.val
  have inKey : (nodeIdBuffer s).Contains p :=
    caller_region_contains_offset _ entry.nodeIdAccess.valid i.val (by have := i.isLt; change i.val < 32; omega)
  have offStack : ¬(stackBuffer s).Contains p := fun h => entry.exclusive p (.inr h) (.inr (.inl inKey))
  have offHeader : ¬(headerBuffer s).Contains p := fun h => entry.exclusive p (.inl h) (.inr (.inl inKey))
  have offTarget : ¬(maskedTarget s packet).Contains p := fun h => offStack
    (regionSlice_inside _ _ _ entry.stackAccess.valid (masked_target_fit s packet) p h)
  unfold atByte
  rw [args.key, read8_of_cell p ((frame p offTarget).trans (entry.maskMemory_frame p offHeader offStack))]
  change s.mem.read8 p = ((maskingKey nodeId)[i.val]'i.isLt).toBitVec
  rw [maskingKey, Vector.getElem_ofFn]
  exact entry.nodeIdEncoding ⟨i.val, by have := i.isLt; omega⟩

theorem MaskEntry.output_bytes {ctr : Addr} {v : State} {packet : ByteArray} {nodeId : NodeId} {iv : Block}
    (_entry : MaskEntry ctr v packet nodeId iv)
    (encoding : EncodedByteList (executeCtrSuccess v).mem (v.readReg64 .x3) (maskOutputList packet nodeId iv)) :
    Bytes (executeCtrSuccess v).mem (v.readReg64 .x3 + 24#64) (mask nodeId iv (masked packet)) := by
  rw [unmasked_agrees]
  intro i hi
  have bound : i < (maskOutputList packet nodeId iv).bytes.size := by
    rw [Array.length_toList] at hi
    exact hi
  have out := encoding.bytes ⟨i, bound⟩
  rw [getElem!_pos (maskOutputList packet nodeId iv).bytes i bound] at out
  rw [Array.getElem_toList]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact out

private theorem child_stack_subset {base : Addr} {s v : State} {packet : ByteList}
    (args : CtrArguments base s v packet) (valid : (stackBuffer s).Valid)
    (p : Addr) (inside : (wrapperStackRegion v).Contains p) : (stackBuffer s).Contains p :=
  regionSlice_inside _ _ _ valid (by change 1424 ≤ 2560; decide) p (args.childStack ▸ inside)

private theorem child_output_subset {base : Addr} {s v : State} {packet : ByteList}
    (args : CtrArguments base s v packet) (valid : (stackBuffer s).Valid)
    (p : Addr) (inside : (wrapperOutputRegion v 520).Contains p) : (stackBuffer s).Contains p :=
  regionSlice_inside _ _ _ valid (by change 1944 + 520 ≤ 2560; decide) p (args.childOutput ▸ inside)

private theorem child_written_subset {ctr : Addr} {v : State} {packet : ByteArray} {nodeId : NodeId} {iv : Block}
    (entry : MaskEntry ctr v packet nodeId iv)
    (p : Addr) (inside : (wrapperWritten v).Contains p) : (wrapperOutputRegion v 520).Contains p := by
  have bound : (maskInputList packet).bytes.size ≤ 496 := (mask_input_wf packet).2.2.2
  have eq : wrapperWritten v =
      regionSlice (wrapperOutputRegion v 520) 8 (16 + (maskInputList packet).bytes.size) := by
    unfold wrapperWritten regionSlice wrapperOutputRegion
    rw [entry.count]
  exact regionSlice_inside _ _ _ entry.regions.outputValid (by change 8 + (16 + _) ≤ 520; omega) p (eq ▸ inside)

structure MaskTrace (base copy ctr : Addr) (s : State) (packet : ByteList) (nodeId : NodeId)
    (iv : Block) (events aesEvents : List InstructionObservation) : Prop where
  fromArguments : ∃ v, v.pc = ctr ∧ CtrArguments base s v packet ∧ MaskEntry ctr v packet.bytes nodeId iv ∧
    aesEvents = wrapperSuccessEvents v
  complete : events = ctrPrefixTrace base copy ctr s packet ++ aesEvents

structure SameInput (s t : State) : Prop where
  stack : s.sp = t.sp
  packet : s.readReg64 .x0 = t.readReg64 .x0
  nodeId : s.readReg64 .x1 = t.readReg64 .x1
  header : s.readReg64 .x2 = t.readReg64 .x2
  continuation : s.readReg64 .lr = t.readReg64 .lr

theorem MaskTrace.public {base copy ctr : Addr} {s t : State} {packet : ByteList} {nodeId : NodeId}
    {a b : Block} {eventsA eventsB aesA aesB : List InstructionObservation}
    (left : MaskTrace base copy ctr s packet nodeId a eventsA aesA)
    (right : MaskTrace base copy ctr t packet nodeId b eventsB aesB)
    (same : SameInput s t) : eventsA = eventsB := by
  obtain ⟨u, uPC, uArgs, uEntry, exactA⟩ := left.fromArguments
  obtain ⟨v, vPC, vArgs, vEntry, exactB⟩ := right.fromArguments
  have stack : localBase s = localBase t := by simp only [localBase, same.stack]
  have regs : ∀ r ∈ ([0#5, 1#5, 2#5, 3#5, 30#5] : List (BitVec 5)),
      u.readReg64 (.gpr r) = v.readReg64 (.gpr r) := by
    intro r inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl
    · exact uArgs.key.trans (same.nodeId.trans vArgs.key.symm)
    · exact uArgs.counter.trans (same.header.trans vArgs.counter.symm)
    · exact uArgs.input.trans (stack.trans vArgs.input.symm)
    · exact uArgs.output.trans ((congrArg (· + 520#64) stack).trans vArgs.output.symm)
    · exact uArgs.returnPC.trans vArgs.returnPC.symm
  have cap : outputCapacity u = outputCapacity v := uEntry.capacity.trans vEntry.capacity.symm
  have count : inputCount u = inputCount v := uEntry.input.count.trans vEntry.input.count.symm
  have offset : u.mem.read64 (u.readReg64 .x2 + 8#64) = v.mem.read64 (v.readReg64 .x2 + 8#64) :=
    uEntry.input.offset.trans vEntry.input.offset.symm
  have agreement : WrapperPublic u v :=
    ⟨⟨uPC.trans vPC.symm, uArgs.stack.trans (stack.trans vArgs.stack.symm), regs⟩, count, cap, offset⟩
  have room : 24 + (inputCount u).toNat ≤ (outputCapacity u).toNat := by
    rw [uEntry.count, uEntry.capacity]
    have bound := (mask_input_wf packet.bytes).2.2.2
    change (maskInputList packet.bytes).bytes.size ≤ 496 at bound
    change 24 + (maskInputList packet.bytes).bytes.size ≤ 520
    omega
  have aes := wrapper_success_public_of_regions uEntry.regions vEntry.regions _ _ agreement uEntry.pc room
    uEntry.key vEntry.key uEntry.live vEntry.live uEntry.code vEntry.code uEntry.literals vEntry.literals
  rw [left.complete, right.complete, exactA, exactB, aes]
  simp only [ctrPrefixTrace, throughMaskedCopyTrace, firstCopyPrefixTrace, stack, same.stack, same.packet, same.header,
    packetPayload, maskedTarget, maskedSource, stackBuffer, inputBuffer]

theorem Entry.unmask {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (size : wellSized packet) (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base)) :
    ∃ (t : State) (events aesEvents : List InstructionObservation) (iv : Block), LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧
      events.length ≤ 48 + 5 * (masked packet.bytes).length + wrapperSuccessBudget (maskInputList packet.bytes).bytes.size ∧
      Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      t.pc = base + 176#64 ∧ t.sp = localBase s ∧ t.status = .Running ∧
      t.readReg64 .x21 = s.readReg64 .x2 ∧ t.readReg64 .x23 = BitVec.ofNat 64 packet.bytes.size ∧
      Bytes t.mem (localBase s + 544#64) (mask nodeId iv (masked packet.bytes)) ∧
      Bytes t.mem (s.readReg64 .x2) iv.toList ∧
      (∀ e ∈ aesEvents, CallAccess (scope base copy ctr loadBE s packet.size) (observedAccessEvent e)) ∧
      (∀ p, ¬(stackBuffer s).Contains p → t.mem.cells p = (maskMemory s packet).cells p) ∧
      (∀ p, (saveBuffer s).Contains p → t.mem.cells p = (frameMem s 96#64).cells p) ∧
      MaskTrace base copy ctr s packet nodeId iv events aesEvents := by
  obtain ⟨v, before, ran, steps, pc, args, encoded, cap, inputFrame, read, exactHead⟩ := entry.prepare_ctr size placed
  obtain ⟨iv, ivAnswer, ivBytes⟩ := entry.ctr_iv size inputFrame
  have wrapperPC : v.pc = CtrRoutine.wrapper.address ctr := by
    rw [pc]
    exact (BitVec.add_zero _).symm
  have maskEntry : MaskEntry ctr v packet.bytes nodeId iv :=
    ⟨wrapperPC, args.live, fun r => ran.keeps_code (entry.ctrImage r),
      ran.keeps_code entry.ctrLiterals, entry.ctr_regions ran args encoded cap read, encoded, cap,
      entry.ctr_key args inputFrame, fun i => by simpa only [atByte, args.counter] using ivBytes i⟩
  have returnOutside (r : CtrRoutine) : (r.program ctr).fetch (v.readReg64 .lr) = none := by
    rw [args.returnPC]
    cases found : (r.program ctr).fetch (base + 176#64) with
    | none => rfl
    | some op =>
      have codeValid : (ctrRegion ctr r).Valid := (codeLoaded_iff.mp (entry.ctrImage r)).2.1
      have callerValid : (imageRegion base).Valid := by
        simpa only [imageRegion, program, Arm64.Program.ofWords] using (codeLoaded_iff.mp entry.wrapperImage).2.1
      have inCaller : (imageRegion base).Contains (base + 176#64) :=
        caller_region_contains_offset _ callerValid 176 (by change 176 < 644; decide)
      have inChild : (ctrRegion ctr r).Contains (base + 176#64) := by
        apply within_region codeValid
        exact fetch_address_in_code found
      exact False.elim (entry.ctrPlacement r _ ⟨inChild, inCaller⟩)
  obtain ⟨aesEvents, aesRun, abi, access, exactAES, budget, _, result, aesFrame⟩ :=
    maskEntry.actual_linked (base := base) (copy := copy) (loadBE := loadBE) (calls := calls) returnOutside
  let t := executeCtrSuccess v
  have frame (p : Addr) (outside : ¬(stackBuffer s).Contains p) :
      t.mem.cells p = (maskMemory s packet).cells p := by
    apply Eq.trans (aesFrame p (fun h => outside (child_stack_subset args entry.stackAccess.valid p h))
      (fun h => outside (child_output_subset args entry.stackAccess.valid p (child_written_subset maskEntry p h))))
    exact inputFrame p (fun h => outside (regionSlice_inside _ _ _ entry.stackAccess.valid (masked_target_fit s packet) p h))
  have clear := maskEntry.output_bytes result
  rw [args.output, BitVec.add_assoc] at clear
  have maskingIv : Bytes t.mem (s.readReg64 .x2) iv.toList := by
    intro i h
    have inside : i < 16 := by simpa using h
    let p := s.readReg64 .x2 + BitVec.ofNat 64 i
    have hByte : (headerBuffer s).Contains p := caller_region_contains_offset _ entry.headerAccess.valid i
      (by change i < 1064; omega)
    have apart : ¬(stackBuffer s).Contains p := fun h => entry.headerStack p ⟨hByte, h⟩
    have copySafe : ¬(maskedTarget s packet).Contains p := fun h =>
      apart (regionSlice_inside _ _ _ entry.stackAccess.valid (masked_target_fit s packet) p h)
    rw [read8_of_cell p ((frame p apart).trans (inputFrame p copySafe).symm)]
    exact ivBytes ⟨i, inside⟩
  have granted (e : InstructionObservation) (seen : e ∈ aesEvents) :
      CallAccess (scope base copy ctr loadBE s packet.size) (observedAccessEvent e) := by
    let child := access e seen
    have parentExclusive (p : Addr) (h : (wrapperScope ctr v 520 520).exclusive p) :
        (scope base copy ctr loadBE s packet.size).exclusive p :=
      .inr (h.elim (child_stack_subset args entry.stackAccess.valid p) (child_output_subset args entry.stackAccess.valid p))
    refine ⟨?_, fun p used => parentExclusive p (child.2.1 p used),
      fun _ no => no.elim, fun _ no => no.elim⟩
    intro p read
    rcases child.1 p read with shared | exclusive
    · rcases shared with key | iv | input | ⟨routine, code⟩ | constants
      · exact .inl (.inr (.inl (regionSlice_inside _ _ _ entry.nodeIdAccess.valid
          (by change 16 ≤ 32; decide) p (args.childKey ▸ key))))
      · exact .inr (.inl (regionSlice_inside _ _ _ entry.headerAccess.valid
          (by change 16 ≤ 1064; decide) p (args.childCounter ▸ iv)))
      · exact .inr (.inr (regionSlice_inside _ _ _ entry.stackAccess.valid
          (by change 1424 + 520 ≤ 2560; decide) p (args.childInput ▸ input)))
      · have fits : (ctrRegion ctr routine).Contains p := by
          unfold ctrRegion
          rw [routineSize]
          exact code
        exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨routine, fits⟩)))))))
      · exact .inl (.inr (.inr (.inr (.inl constants))))
    · exact .inr (parentExclusive p exclusive)
  have saved (p : Addr) (inside : (saveBuffer s).Contains p) :
      t.mem.cells p = (frameMem s 96#64).cells p := by
    have apart (off n : Nat) (fit : off + n ≤ 2464) :
        ¬ (regionSlice (stackBuffer s) off n).Contains p := fun hit =>
      regionSlices_disjoint (stackBuffer s) off n 2464 96 entry.stackAccess.valid fit
        (by change 2560 ≤ 2560; decide) p ⟨hit, save_slice s ▸ inside⟩
    have maskFit : 1448 + (masked packet.bytes).length ≤ 2464 := by
      rw [masked_length]
      have := Nat.min_le_left 496 (packet.bytes.size - 16)
      omega
    exact (aesFrame p (fun h => apart 0 1424 (by decide) (args.childStack ▸ h))
      (fun h => apart 1944 520 (by decide) (args.childOutput ▸ child_written_subset maskEntry p h))).trans
      ((inputFrame p (apart 1448 (masked packet.bytes).length maskFit)).trans (entry.maskMemory_saved p inside))
  refine ⟨t, _, aesEvents, iv, ran.append aesRun, ?_, ivAnswer, abi.pc.trans args.returnPC,
    abi.stack.trans args.stack, abi.running,
    (abi.saved ⟨4, by decide⟩).trans args.savedHeader, (abi.saved ⟨6, by decide⟩).trans args.total,
    clear, maskingIv, granted, frame, saved, ⟨⟨v, pc, args, maskEntry, exactAES⟩, by rw [exactHead]⟩⟩
  rw [List.length_append]
  omega

end Discv5.PacketDecode.ARM64
