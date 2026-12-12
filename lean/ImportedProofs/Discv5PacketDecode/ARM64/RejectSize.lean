import ImportedProofs.Discv5PacketDecode.ARM64.TraceFrame

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.AES128CTR.ARM64 (ctrFrameLeaveEvents)
open Crypto.HMACSHA256 (stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister frameMem enteredState writeWords_word writeWords_canRead)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def rejectionTrace (pc sp packet link : Addr) (count : Nat) : List InstructionObservation :=
  setupTrace pc sp packet ++ lengthEvents (pc + 52#64) (sp - 1136#64) count ++
    ctrFrameLeaveEvents (pc + 612#64) (sp - 1136#64) link 1040#12

theorem size_rejected {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (bad : packet.bytes.size < 63 ∨ 1280 < packet.bytes.size) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧ events.length ≤ 25 ∧
      t.status = .Running ∧ t.readReg64 .x0 = 6#64 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧
      t.readReg64 .x18 = s.readReg64 .x18 ∧
      (∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬ (saveBuffer s).Contains p → t.mem.cells p = s.mem.cells p) ∧
      events = rejectionTrace base s.sp (s.readReg64 .x0) (s.readReg64 .lr) packet.bytes.size := by
  let bytes := BitVec.ofNat 64 packet.bytes.size
  let start := atSize s bytes
  let checked := lengthExit start bytes
  have first := entry.setup_linked
  have count : start.readReg64 .x23 = bytes := by
    simp [start, atSize, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have countBound : packet.bytes.size < 2^64 := by
    obtain ⟨_, _, _, payload⟩ := entry.packetLayout
    have := entry.packetSize
    omega
  have bytesNat : bytes.toNat = packet.bytes.size := by
    simp only [bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countBound]
  have startPC : start.pc = base + 52#64 := by
    change s.pc + 48#64 + 4#64 = _
    rw [entry.pc, BitVec.add_assoc]
    rfl
  obtain ⟨guardEvents, guardRun, guardCount, guardTrace⟩ := length_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    startPC (first.keeps_code entry.wrapperImage) (show start.status = .Running from entry.live)
  rw [count] at guardRun guardCount guardTrace
  have checkedPC : checked.pc = base + 612#64 := by
    change (lengthExit start bytes).pc = _
    rw [lengthExit_pc, bytesNat, if_pos bad, startPC, BitVec.add_assoc]
    rfl
  have frame := lengthExit_frame start bytes
  have checkedStack : checked.sp = localBase s := frame.2.2.1
  have checkedMem : checked.mem = frameMem s 96#64 := frame.1
  have checkedLive : checked.status = .Running := frame.2.1.trans entry.live
  have checkedStatus : checked.readReg64 .x0 = 6#64 := by
    change checked.regs.read 0#5 = _
    rw [show checked.regs = start.regs from frame.2.2.2]
    simp [start, atSize, beforeCount, enteredState, State.advancePC, State.setPC, State.writeReg64,
      RegFile.read, RegFile.write]
  have checkedPlatform : checked.readReg64 .x18 = s.readReg64 .x18 := by
    change checked.regs.read 18#5 = s.regs.read 18#5
    rw [show checked.regs = start.regs from frame.2.2.2]
    simp [start, atSize, beforeCount, enteredState, State.advancePC, State.setPC, State.writeReg64,
      RegFile.read, RegFile.write, State.setMem]
  have top : checked.sp + 1040#64 = s.sp - 96#64 := by
    rw [checkedStack, localBase]
    bv_omega
  have room : 96 ≤ s.sp.toNat := by have := entry.stackAvailable; omega
  have valid : (saveBuffer s).Valid := stackRegion_valid s.sp 96 room
  have spAligned : (restoreBase checked).spAligned = true := by
    change (checked.sp + 1040#64 &&& 15#64 == 0#64) = true
    rw [top]
    exact beq_iff_eq.mpr (low_mask _ (stackRegion_aligned s.sp 96 entry.stackAligned (by decide) room))
  have savedRead (i : Fin 12) : checked.mem.canRead (checked.sp + 1040#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [top, checkedMem]
    apply writeWords_canRead
    exact caller_region_read s.mem (saveBuffer s) valid
      (fun p h => entry.stackAccess.bytes p (save_in_stack s entry.stackAvailable p h)) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
  have saved (i : Fin 12) : checked.mem.read64 (checked.sp + 1040#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    rw [top, checkedMem]
    exact writeWords_word _ _ _ 12 _ i.isLt (by decide)
  have ran := first.append guardRun
  have retired := leave_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    checkedPC (ran.keeps_code entry.wrapperImage) checkedLive spAligned savedRead
  have ⟨returned, stack, mem, live, status, platform, regs⟩ := restored_abi s checked checkedStack saved
  refine ⟨_, _, ran.append retired, ?_, live.trans checkedLive, status.trans checkedStatus, returned,
    stack, platform.trans checkedPlatform, regs, ?_, ?_⟩
  · simp only [List.length_append]
    change 13 + guardEvents.length + 8 ≤ 25
    rw [guardCount]
    split <;> decide
  · intro p outside
    rw [mem, checkedMem]
    exact untouched_after_save s valid p outside

  · unfold rejectionTrace
    obtain ⟨aligned, saveAligned, writes, read⟩ := entry.setup_grants
    have startSp : start.sp = s.sp - 1136#64 := rfl
    have savedLR : checked.mem.read64 (checked.sp + 1040#64 + 8#64) = s.readReg64 .lr := saved 1
    rw [setup_trace s aligned saveAligned writes read, entry.pc, guardTrace, startPC, startSp, bytesNat,
      leave_trace checked _ spAligned savedRead savedLR, checkedPC, checkedStack]
    rfl

end Discv5.PacketDecode.ARM64
