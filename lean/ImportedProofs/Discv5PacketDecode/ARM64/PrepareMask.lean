import ImportedProofs.Discv5PacketDecode.ARM64.MaskLists
import ImportedProofs.Discv5PacketDecode.ARM64.TraceFrame
import ImportedProofs.Discv5PacketDecode.ARM64.EnterCall
import ImportedProofs.Discv5PacketDecode.ARM64.MaskCall

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents enteredState frameMem read64_eq_of_cells writeWords_canRead
  writeWords_canWrite)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def afterLength (s : State) (packet : ByteList) : State :=
  let count := BitVec.ofNat 64 packet.bytes.size
  lengthExit (atSize s count) count

def wellSized (packet : ByteList) : Prop := 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280

def packetPayload (s : State) (packet : ByteList) : Addr :=
  s.readReg64 .x0 + BitVec.ofNat 64 packet.offset

theorem afterLength_regs (s : State) (packet : ByteList) :
    let ready := afterLength s packet
    ready.readReg64 .x19 = s.readReg64 .x0 ∧ ready.readReg64 .x20 = s.readReg64 .x1 ∧
      ready.readReg64 .x21 = s.readReg64 .x2 ∧ ready.readReg64 .x23 = BitVec.ofNat 64 packet.bytes.size := by
  have frame := (lengthExit_frame (atSize s (BitVec.ofNat 64 packet.bytes.size))
    (BitVec.ofNat 64 packet.bytes.size)).2.2.2
  change (afterLength s packet).regs = _ at frame
  simp [State.readReg64, frame, atSize, beforeCount, enteredState, State.advancePC, State.setPC,
    State.setMem, State.writeReg64, RegFile.read, RegFile.write]

def lengthPrefixTrace (base sp packetAddr : Addr) (count : Nat) : List InstructionObservation :=
  setupTrace base sp packetAddr ++ lengthEvents (base + 52#64) (sp - 1136#64) count

theorem Entry.length_valid {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (size : wellSized packet) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (afterLength s packet) ∧
      events.length ≤ 17 ∧ (afterLength s packet).pc = base + 68#64 ∧
      events = lengthPrefixTrace base s.sp (s.readReg64 .x0) packet.bytes.size := by
  let count := BitVec.ofNat 64 packet.bytes.size
  let start := atSize s count
  have first := entry.setup_linked
  have reg : start.readReg64 .x23 = count := by
    simp [start, atSize, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have startPC : start.pc = base + 52#64 := by
    change s.pc + 48#64 + 4#64 = _
    rw [entry.pc, BitVec.add_assoc]
    rfl
  have countNat : count.toNat = packet.bytes.size := by
    have bound : packet.bytes.size < 2^64 := by have := size.2; omega
    simp only [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  obtain ⟨events, run, steps, exactGuard⟩ := length_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    startPC (first.keeps_code entry.wrapperImage) (show start.status = .Running from entry.live)
  rw [reg] at run steps exactGuard
  have lower : ¬ count.toNat < 63 := by rw [countNat]; exact Nat.not_lt.mpr size.1
  have upper : ¬ 1280 < count.toNat := by rw [countNat]; exact Nat.not_lt.mpr size.2
  rw [if_neg lower] at steps
  refine ⟨_, first.append run, ?_, ?_, ?_⟩
  · rw [List.length_append, steps]
    change 13 + 4 ≤ 17
    decide
  · change (lengthExit start count).pc = _
    rw [lengthExit_pc, if_neg (fun bad => bad.elim lower upper), startPC, BitVec.add_assoc]
    rfl
  · unfold lengthPrefixTrace
    obtain ⟨aligned, saveAligned, writes, reads⟩ := entry.setup_grants
    rw [setup_trace s aligned saveAligned writes reads, entry.pc, exactGuard, startPC, countNat]
    rfl

def ivPrefixTrace (base sp packetAddr payload header : Addr) (count : Nat) : List InstructionObservation :=
  lengthPrefixTrace base sp packetAddr count ++
    ivTrace (base + 68#64) (sp - 1136#64) packetAddr payload header

theorem Entry.iv_ready {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (validSize : wellSized packet) :
    let u := ivStaged (afterLength s packet)
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events u ∧
      events.length ≤ 21 ∧ u.pc = base + 84#64 ∧
      u.sp = localBase s ∧ u.status = .Running ∧
      u.readReg64 .x22 = packetPayload s packet ∧
      u.mem = (((frameMem s 96#64).write64 (s.readReg64 .x2) (s.mem.read64 (packetPayload s packet))).write64
        (s.readReg64 .x2 + 8#64) (s.mem.read64 (packetPayload s packet + 8#64))) ∧
      events = ivPrefixTrace base s.sp (s.readReg64 .x0) (packetPayload s packet) (s.readReg64 .x2)
        packet.bytes.size := by
  let ready := afterLength s packet
  let u := ivStaged ready
  obtain ⟨events, run, budget, readyPC, exactHead⟩ := entry.length_valid validSize
  obtain ⟨packetReg, _, headerReg, _⟩ := afterLength_regs s packet
  have frame := lengthExit_frame (atSize s (BitVec.ofNat 64 packet.bytes.size))
    (BitVec.ofNat 64 packet.bytes.size)
  have memory : ready.mem = frameMem s 96#64 := frame.1
  have currentStack : ready.sp = localBase s := frame.2.2.1
  have live : ready.status = .Running := frame.2.1.trans entry.live
  obtain ⟨minOffset, _, offsetFits, payloadFits⟩ := entry.packetLayout
  have Pcap : 24 ≤ packet.size := by omega
  have valid : (saveBuffer s).Valid := stackRegion_valid s.sp 96 (by have := entry.stackAvailable; omega)
  have packetSame (p : Addr) (present : (inputBuffer s packet.size).Contains p) :
      (frameMem s 96#64).cells p = s.mem.cells p := by
    apply untouched_after_save s valid p
    intro modified
    exact entry.exclusive p (.inr (save_in_stack s entry.stackAvailable p modified)) (.inl present)
  have qword (off : Nat) (bound : off + 8 ≤ packet.size) : (frameMem s 96#64).read64
      (s.readReg64 .x0 + BitVec.ofNat 64 off) = s.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact packetSame _ (caller_region_contains_offset (inputBuffer s packet.size) entry.packetAccess.valid
      (off + i.val) (by change off + i.val < packet.size; have := i.isLt; omega))
  have offsetStable := qword 8 (by omega)
  have address : packetPointer ready = packetPayload s packet := by
    unfold packetPointer packetPayload
    rw [packetReg, memory, offsetStable, entry.packetEncoding.offset]
  have read (off : Nat) (fits : off + 8 ≤ packet.size) :
      ready.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true := by
    rw [memory]
    exact writeWords_canRead _ _ _ _ _ _
      (caller_region_read _ _ entry.packetAccess.valid entry.packetAccess.bytes off 8 fits)
  have offset : ready.mem.canRead (ready.readReg64 .x19 + 8#64) 8 = true := by
    rw [packetReg]
    exact read 8 (by omega)
  have firstWord : ready.mem.canRead (packetPointer ready) 8 = true := by
    rw [address]
    exact read packet.offset (by have := validSize.1; omega)
  have secondWord : ready.mem.canRead (packetPointer ready + 8#64) 8 = true := by
    rw [address, packetPayload, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read (packet.offset + 8) (by have := validSize.1; omega)
  have write (off : Nat) (fits : off + 8 ≤ 1064) :
      ready.mem.canWrite (s.readReg64 .x2 + BitVec.ofNat 64 off) 8 = true := by
    rw [memory, frameMem, writeWords_canWrite]
    exact caller_region_write _ _ entry.headerAccess.valid entry.headerAccess.writes off 8 fits
  have firstStore : ready.mem.canWrite (ready.readReg64 .x21) 8 = true := by
    rw [headerReg]
    simpa using write 0 (by decide)
  have secondStore : ready.mem.canWrite (ready.readReg64 .x21 + 8#64) 8 = true := by
    rw [headerReg]
    exact write 8 (by decide)
  have stage := iv_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) readyPC
    (run.keeps_code entry.wrapperImage) live offset firstWord secondWord firstStore secondStore
  refine ⟨_, run.append stage, ?_, ?_, currentStack, live, ?_, ?_, ?_⟩
  · rw [List.length_append]
    change events.length + 4 ≤ 21
    omega
  · change ready.pc + 16#64 = _
    rw [readyPC, BitVec.add_assoc]
    rfl
  · change (ivStaged ready).readReg64 .x22 = _
    simpa [ivStaged, State.setPC, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using address
  · change ((ready.mem.write64 (ready.readReg64 .x21) (ready.mem.read64 (packetPointer ready))).write64
      (ready.readReg64 .x21 + 8#64) (ready.mem.read64 (packetPointer ready + 8#64))) = _
    rw [address, headerReg, memory]
    have low := qword packet.offset (by have := validSize.1; omega)
    have high := qword (packet.offset + 8) (by have := validSize.1; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at high
    rw [packetPayload, low, high]
  · unfold ivPrefixTrace
    rw [exactHead, (iv_effects ready offset firstWord secondWord firstStore secondStore).2,
      readyPC, currentStack, packetReg, address, headerReg]
    rfl

def maskCopyState (s : State) (packet : ByteList) : State :=
  maskedCopyArgs (counted (ivStaged (afterLength s packet)))

def selectedSize (s : State) (packet : ByteList) : Addr :=
  selectedCount (ivStaged (afterLength s packet))

theorem local_base_eq (s : State) : localBase s = (stackBuffer s).base + 1424#64 := by
  change s.sp - 1136#64 = (s.sp - 2560#64) + 1424#64
  bv_omega

def maskPrefixTrace (base sp packetAddr payload header : Addr) (count : Nat) : List InstructionObservation :=
  let stack := sp - 1136#64
  ivPrefixTrace base sp packetAddr payload header count ++
    [sequential (base + 84#64) stack, sequential (base + 88#64) stack,
      sequential (base + 92#64) stack, sequential (base + 96#64) stack] ++
    maskListTrace (base + 100#64) stack

theorem Entry.mask_copy_ready {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (size : wellSized packet) :
    let t := maskCopyState s packet
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧
      events.length ≤ 38 ∧ t.pc = base + 152#64 ∧ t.status = .Running ∧
      t.readReg64 .x0 = localBase s + 24#64 ∧
      t.readReg64 .x1 = packetPayload s packet + 16#64 ∧
      (t.readReg64 .x2).toNat = (masked packet.bytes).length ∧ t.sp = localBase s ∧
      t.mem = listHeader (listHeader
        (((frameMem s 96#64).write64 (s.readReg64 .x2) (s.mem.read64 (packetPayload s packet))).write64
          (s.readReg64 .x2 + 8#64) (s.mem.read64 (packetPayload s packet + 8#64)))
        (localBase s) 520#64 (selectedSize s packet)) (localBase s + 520#64) 520#64 0#64 ∧
      events = maskPrefixTrace base s.sp (s.readReg64 .x0) (packetPayload s packet) (s.readReg64 .x2)
        packet.bytes.size := by
  let iv := ivStaged (afterLength s packet)
  let c := counted iv
  let t := maskedCopyArgs c
  obtain ⟨events, run, steps, pc, sp, live, payload, mem, exactHead⟩ := entry.iv_ready size
  have runCount := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE)
    (count_checked calls) pc (run.keeps_code entry.wrapperImage)
    (show (runDecoded countOps iv).status = .Running by rw [count_effect]; exact live)
  rw [count_effect] at runCount
  have countPC : c.pc = base + 100#64 := by
    change iv.pc + 16#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have align : c.spAligned = true := by
    change iv.spAligned = true
    unfold State.spAligned
    rw [sp]
    have aligned : (localBase s).toNat % 16 = 0 := by
      unfold localBase
      rw [BitVec.toNat_sub_of_le (by change 1136 ≤ s.sp.toNat; have := entry.stackAvailable; omega)]
      change (s.sp.toNat - 1136) % 16 = 0
      have := entry.stackAligned
      omega
    exact decide_eq_true (low_mask _ aligned)
  have writes (n : Nat) (allowed : n = 0 ∨ n = 8 ∨ n = 16 ∨ n = 520 ∨ n = 528 ∨ n = 536) :
      c.mem.canWrite (c.sp + BitVec.ofNat 64 n) 8 = true := by
    change iv.mem.canWrite (iv.sp + BitVec.ofNat 64 n) 8 = true
    rw [mem, sp, local_base_eq s, BitVec.add_assoc, ← BitVec.ofNat_add, canWrite_write64, canWrite_write64,
      frameMem, writeWords_canWrite]
    exact caller_region_write _ _ entry.stackAccess.valid entry.stackAccess.writes (1424 + n) 8
      (by change 1424 + n + 8 ≤ 2560; omega)
  have lists := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (list_checked calls)
    countPC (runCount.keeps_code (run.keeps_code entry.wrapperImage))
    (show (runDecoded listOps c).status = .Running by rw [lists_effect _ align writes]; exact live)
  rw [lists_effect _ align writes] at lists
  have actualCount : (iv.readReg64 .x23).toNat = packet.bytes.size := by
    have initial := (afterLength_regs s packet).2.2.2
    have fits : packet.bytes.size < 2^64 := by have := size.2; omega
    have value : iv.readReg64 .x23 = BitVec.ofNat 64 packet.bytes.size := by
      simpa [iv, ivStaged, State.setPC, State.setMem, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write] using initial
    rw [value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  refine ⟨_, (run.append runCount).append lists, ?_, ?_, live, ?_, ?_, ?_, sp, ?_, ?_⟩
  · simp only [List.length_append]
    change events.length + 4 + 13 ≤ 38
    omega
  · change c.pc + 52#64 = _
    rw [countPC, BitVec.add_assoc]
    rfl
  · change iv.sp + 24#64 = _
    rw [sp]
  · change iv.readReg64 .x22 + 16#64 = _
    rw [payload]
  · change (selectedCount iv).toNat = _
    exact selected_length iv packet.bytes (by have := size.1; omega) actualCount

  · change (listHeader (listHeader iv.mem iv.sp 520#64 (selectedSize s packet))
        (iv.sp + 520#64) 520#64 0#64) = _
    rw [mem, sp]
  · unfold maskPrefixTrace
    have cStack : c.sp = localBase s := sp
    rw [exactHead, (count_effects iv).2, pc, sp, (lists_effects c align writes).2, countPC, cStack]
    simp only [BitVec.add_assoc, localBase]
    rfl

end Discv5.PacketDecode.ARM64
