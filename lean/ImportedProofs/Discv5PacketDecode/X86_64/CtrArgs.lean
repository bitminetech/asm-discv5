import ImportedProofs.Discv5PacketDecode.X86_64.IvData

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64 (Event byteView byteView_read64)
open EthLibPacket.Networking.Discv5 (NodeId maskingKey)
open EthLibPacket.Cryptography.Aes (Block)

theorem mask_target_base (initial : Cpu) (packet : ByteList) :
    (maskTarget initial packet).base = privateStack initial + 24#64 :=
  (privateStack_base initial 24).symm

theorem mask_input_encoding {initial : Cpu} {m : Mem} {packet : ByteList}
    (words : DescriptorWords m (privateStack initial) (BitVec.ofNat 64 (maskInput packet.bytes).bytes.size))
    (bytes : Bytes m ((maskTarget initial packet).base) (masked packet.bytes)) :
    EncodedByteList (byteView m) (privateStack initial) (maskInput packet.bytes) := by
  have capacity : m.readSize .q (privateStack initial) = 520#64 := by
    simpa only [wordAt, BitVec.add_zero] using words.capacity
  refine ⟨(byteView_read64 _ _).symm.trans capacity, (byteView_read64 _ _).symm.trans words.offset,
    (byteView_read64 _ _).symm.trans words.bytes, ?_⟩
  intro i
  have fit : i.val < (masked packet.bytes).length :=
    mask_list_length packet.bytes ▸ i.isLt
  have read := bytes i.val fit
  rw [mask_target_base, BitVec.add_assoc, ← BitVec.ofNat_add] at read
  rw [getElem!_pos (maskInput packet.bytes).bytes i.val i.isLt]
  change m.read (privateStack initial + BitVec.ofNat 64 (24 + i.val)) =
    ((masked packet.bytes).toArray[i.val]'(by rw [List.size_toArray]; exact fit)).toBitVec
  simpa only [List.getElem_toArray] using read

set_option maxHeartbeats 4000000 in
theorem Entry.node_key {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) :
    ∀ i : Fin 16, initial.mem.read (Crypto.ChaCha20.atByte initial.regs.rsi i.val) =
      (maskingKey node)[i].toBitVec := by
  intro i
  have fit : i.val < node.toList.length := by
    rw [Vector.length_toList]
    exact Nat.lt_trans i.isLt (by decide)
  change initial.mem.read (initial.regs.rsi + BitVec.ofNat 64 i.val) =
    (Vector.ofFn (fun j : Fin 16 => node[j.val]))[i.val].toBitVec
  rw [Vector.getElem_ofFn]
  simpa only [Vector.getElem_toList] using entry.nodeBytes i.val fit

private def ctrPath : List (Nat × Instr) := [168, 171, 175, 179].zip setCtrArguments

def callEvent (p : Program) (callee : Callee) (stack : Val) : Crypto.X86_64.Event :=
  (callee.pc p, callee.op p, [⟨true, stack - 8#64, 8⟩])

def ctrArgumentEvents (p : Program) (stack : Val) : List Crypto.X86_64.Event :=
  (ctrPath.map fun (off, op) => (p.wrapper + BitVec.ofNat 64 off, op, [])) ++ [callEvent p .ctr stack]

theorem ctr_argument_events {p : Program} {s : Cpu} (pc : s.rip = p.wrapper + 168#64) (live : s.ms = none) :
    linearEvents setCtrArguments s = ctrPath.map (fun (off, op) => (p.wrapper + BitVec.ofNat 64 off, op, [])) := by
  simp only [linearEvents, setCtrArguments, step_move, step_pointer, live]
  simp [ctrPath, setCtrArguments, pc, BitVec.add_assoc, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, move, pointer]

private theorem Entry.ctr_args_path {p : Program} {a : Authority} {initial current : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (images : Images p current)
    (pc : current.rip = p.wrapper + 168#64) (live : current.ms = none) :
    ∃ trace, Linear p a setCtrArguments current trace (runLinear setCtrArguments current) := by
  apply entry.execute_path (path := ctrPath) images
  simp only [ctrPath, setCtrArguments, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
  repeat' apply And.intro
  · exact .empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl
  · apply ReadyStep.empty <;> first | decide +kernel | rfl | simp [step_move, pc, live, BitVec.add_assoc]
  · apply ReadyStep.empty <;>
      first | decide +kernel | rfl | simp [step_move, step_pointer, pc, live, BitVec.add_assoc]
  · apply ReadyStep.empty <;>
      first | decide +kernel | rfl | simp [step_move, step_pointer, pc, live, BitVec.add_assoc]
  · exact True.intro

theorem Entry.ctr_args {p : Program} {a : Authority} {initial current : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (images : Images p current) (pc : current.rip = p.wrapper + 168#64) (live : current.ms = none)
    (sp : current.regs.get .rsp = privateStack initial)
    (keyPtr : current.regs.get .rbp = initial.regs.get .rsi)
    (ivPtr : current.regs.get .r12 = initial.regs.get .rdx)
    (key : ∀ i : Fin 16, current.mem.read (Crypto.ChaCha20.atByte initial.regs.rsi i.val) =
      (maskingKey node)[i].toBitVec)
    (counter : ∀ i : Fin 16, current.mem.read (initial.regs.rdx + BitVec.ofNat 64 i.val) = iv[i].toBitVec)
    (input : EncodedByteList (byteView current.mem) (privateStack initial) (maskInput packet.bytes))
    (capacity : wordAt current.mem (privateStack initial) 520 = 520#64)
    (length : current.regs.r14 = BitVec.ofNat 64 packet.bytes.size) :
    ∃ trace child, Replay p.wrapper p.calls a current trace child ∧
      CtrReady p initial child packet.bytes node iv ∧
      Discv5.Copy.X86_64.continuation child = p.wrapper + 192#64 ∧
      child.regs.get .r12 = initial.regs.get .rdx ∧ child.regs.r14 = BitVec.ofNat 64 packet.bytes.size ∧
      (∀ x, ¬(childSlot initial).Contains x → child.mem.read x = current.mem.read x) ∧
      trace = ctrArgumentEvents p (privateStack initial) := by
  obtain ⟨setupEvents, ran⟩ := entry.ctr_args_path images pc live
  let before := runLinear setCtrArguments current
  let child := CallState before p.ctr
  obtain ⟨callIP, callLive, _, callMem, keyAt, ivAt, inAt, outAt, spAt, keptHeader, keptLength⟩ := ctr_args_state current live
  have atCall : before.rip = Callee.ctr.pc p := by rw [callIP, pc, BitVec.add_assoc]; rfl
  have beforeSP : before.regs.get .rsp = privateStack initial := spAt.trans sp
  have loaded := entry.replay_images images ran.replay
  have called := Callee.retired .ctr before callLive atCall loaded.wrapper entry.relocations
    (entry.call_target .ctr) (entry.call_grants .ctr atCall beforeSP)
  have all := ran.replay.append called
  have ptr : CtrPointers initial child := by
    refine ⟨?_, keyAt.trans keyPtr, ivAt.trans ivPtr, inAt.trans sp, ?_⟩
    · change before.regs.get .rsp - 8#64 = _
      rw [beforeSP, privateStack, BitVec.sub_sub]
      rfl
    · exact outAt.trans (congrArg (· + 520#64) sp)
  have childHold (x : Val) (outside : ¬(childSlot initial).Contains x) :
      child.mem.read x = current.mem.read x :=
    (call_write_frame beforeSP entry.child_slot_valid outside).trans (congrArg (fun m : Mem => m.read x) callMem)
  have stackFit : 1432 + 520 ≤ (stackRegion initial).bytes := by change 1952 ≤ 2544; decide
  have dataHold (x : Val) (hit : (regionSlice (stackRegion initial) 1432 520).Contains x) :
      child.mem.read x = current.mem.read x :=
    childHold x (fun h => regionSlices_disjoint _ 1424 8 1432 520 entry.stack_valid (by decide) stackFit x ⟨h, hit⟩)
  have childInput : EncodedByteList (byteView child.mem) (child.regs.get .rdx) (maskInput packet.bytes) := by
    rw [ptr.input]
    change EncodedByteList (byteView child.mem) (privateStack initial) _
    have start : privateStack initial = (stackRegion initial).base + BitVec.ofNat 64 1432 := by
      simpa using privateStack_base initial 0
    rw [start] at input ⊢
    have valid := regionSlice_valid _ _ _ entry.stack_valid stackFit
    have copied := encoded_agree valid dataHold 0 (mask_input_wf packet.bytes) (by decide : 0 + 520 ≤ 520)
      (by simpa [regionSlice] using input)
    simpa [regionSlice] using copied
  have childCap : wrapperOutputCapacity child = 520#64 := by
    unfold wrapperOutputCapacity
    rw [ptr.output]
    change child.mem.readSize .q (privateStack initial + 520#64) = _
    refine (read_word_congr current.mem child.mem _ ?_).trans capacity
    intro i fit
    apply childHold
    have held : (regionSlice (stackRegion initial) 1952 8).Contains
        (privateStack initial + 520#64 + BitVec.ofNat 64 i) := by
      rw [privateStack_base initial 520]
      exact caller_region_contains_offset _ (regionSlice_valid _ _ _ entry.stack_valid (by change 1960 ≤ 2544; decide)) i fit
    exact fun h => regionSlices_disjoint _ 1424 8 1952 8 entry.stack_valid (by decide)
      (by change 1960 ≤ 2544; decide) _ ⟨h, held⟩
  refine ⟨_, child, all, ⟨ptr, callLive, rfl, entry.called_images loaded beforeSP _, ?_, ?_, childInput,
    childCap, ?_⟩, ?_, keptHeader.trans ivPtr, keptLength.trans length, childHold, ?_⟩
  · intro i
    rw [ptr.key]
    change child.mem.read (Crypto.ChaCha20.atByte initial.regs.rsi i.val) = _
    have fit : i.val < (nodeIdRegion initial).bytes := by have := i.isLt; change i.val < 32; omega
    have held : (p.scope initial packet.size).shared (Crypto.ChaCha20.atByte initial.regs.rsi i.val) :=
      .inr (.inl (caller_region_contains_offset _ entry.nodePlaced i.val fit))
    rw [childHold _ (fun h => entry.apart _ held (entry.child_slot_inside h))]
    exact key i
  · intro i
    rw [ptr.counter]
    change child.mem.read (initial.regs.rdx + BitVec.ofNat 64 i.val) = _
    have fit : i.val < (headerRegion initial).bytes := by have := i.isLt; change i.val < 1064; omega
    have held := caller_region_contains_offset (headerRegion initial) entry.headerPlaced i.val fit
    rw [childHold (initial.regs.rdx + BitVec.ofNat 64 i.val) (fun h => entry.stackHeader _ ⟨regionSlice_inside _ _ _ entry.stack_valid
      (by decide : 1424 + 8 ≤ 2544) _ h, held⟩)]
    exact counter i
  · change canonical (Discv5.Copy.X86_64.continuation child) = true
    rw [call_return_slot]
    exact (entry.continuation_site .ctr atCall).2
  · rw [call_return_slot, atCall, Callee.pc, BitVec.add_assoc]
    rfl
  · rw [ran.events_eq, ctr_argument_events pc live, atCall, beforeSP, ctrArgumentEvents, callEvent]

end Discv5.PacketDecode.X86_64
