import ImportedProofs.Discv5MessageDecrypt.ARM64.ControlFlow
import Proofs.AES128CTR.ARM64TraceFrames

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem enteredState enter_code)
open Crypto.AES128CTR.ARM64 (ctrFrameEnterEvents ctr_frame_enter_events ctr_frame_leave_events
  ctrFrameLeaveEvents)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def setupTrace (pc sp header packet : BitVec 64) : List InstructionObservation :=
  let low := sp - 1408#64
  ctrFrameEnterEvents pc sp 1312#12 ++
    [⟨pc + 32#64, pc + 36#64, low, low, []⟩,
     ⟨pc + 36#64, pc + 40#64, low, low, []⟩,
     ⟨pc + 40#64, pc + 44#64, low, low, []⟩,
     ⟨pc + 44#64, pc + 48#64, low, low, []⟩,
     ⟨pc + 48#64, pc + 52#64, low, low, []⟩,
     ⟨pc + 52#64, pc + 56#64, low, low, [⟨false, header + 544#64, 8⟩]⟩,
     ⟨pc + 56#64, pc + 60#64, low, low, [⟨false, packet + 16#64, 8⟩]⟩]

theorem setup_trace (s : State) (aligned : s.spAligned = true)
    (saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (rdHeader : (frameMem s 96#64).canRead (headerCountAddress s) 8 = true)
    (rdPacket : (frameMem s 96#64).canRead (packetCountAddress s) 8 = true) :
    decodedEvents setupInstructions s = setupTrace s.pc s.sp (s.readReg64 .x0) (s.readReg64 .x2) := by
  change decodedEvents (Crypto.Poly1305.ARM64.callerEnter 1312#12 ++ _) s = _
  rw [decodedEvents_append, ctr_frame_enter_events _ _ aligned saveAligned writable]
  unfold setupTrace
  congr 1
  rw [Crypto.Poly1305.ARM64.callerEnter, Crypto.Poly1305.ARM64.run_append, enter_code _ _ aligned saveAligned writable]
  rw [show runDecoded [Crypto.Poly1305.ARM64.subImm .sp .sp 1312#12]
      (enteredState s 96#64) = Crypto.Poly1305.ARM64.reserveLocals (enteredState s 96#64) 1312#12 from
    Crypto.Poly1305.ARM64.reserve_locals _ _]
  simp (config := {decide := true}) [headerCountAddress, packetCountAddress, State.readReg64, RegFile.read] at rdHeader rdPacket
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses,
    Crypto.ChaCha20.ARM64.execute, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    execMoveWide, execLdr, checkRegSPAligned, checkAddrSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSized, MemWidth.bytes, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
    State.setPC, State.advancePC, RegFile.read, RegFile.write, State.setMem,
    Crypto.Poly1305.ARM64.reserveLocals, enteredState, BitVec.add_assoc,
    headerCountAddress, packetCountAddress, BitVec.sub_sub, rdHeader, rdPacket]

def linearEvent (pc sp : BitVec 64) (accesses : List DataAccess := []) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, accesses⟩

def copyArgsTrace (pc sp packet : BitVec 64) : List InstructionObservation :=
  [linearEvent pc sp [⟨true, sp + 16#64, 8⟩],
   linearEvent (pc + 4#64) sp,
   linearEvent (pc + 8#64) sp [⟨true, sp, 8⟩],
   linearEvent (pc + 12#64) sp,
   linearEvent (pc + 16#64) sp [⟨true, sp + 8#64, 8⟩],
   linearEvent (pc + 20#64) sp [⟨false, packet + 8#64, 8⟩],
   linearEvent (pc + 24#64) sp,
   linearEvent (pc + 28#64) sp,
   linearEvent (pc + 32#64) sp,
   linearEvent (pc + 36#64) sp]

theorem copy_arguments_trace (s : State) (aligned : s.spAligned = true)
    (count : s.mem.canWrite (s.sp + 16#64) 8 = true)
    (capacity : s.mem.canWrite s.sp 8 = true)
    (offset : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (packetOffset : (copyDescriptor s).canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    decodedEvents copyArguments s = copyArgsTrace s.pc s.sp (s.readReg64 .x21) := by
  simp (config := {decide := true}) [copyDescriptor, State.readReg64, RegFile.read] at packetOffset
  simp only [State.spAligned] at aligned
  simp (config := {decide := true}) [copyArguments, copyArgsTrace, linearEvent, decodedEvents,
    instructionObservation, dataAccesses, Crypto.ChaCha20.ARM64.execute, execInstWithSvc,
    execAddSubShift, execAddSubImm, evalAddSub, execMoveWide, execLdr, execStr, execLogicalShift,
    evalLogical, shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, MemWidth.bytes, Memory.readSized, Memory.writeSized, State.spAligned, State.setMem,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, count, capacity, offset, aligned, packetOffset, BitVec.add_assoc]

def gcmArgsTrace (pc sp : BitVec 64) : List InstructionObservation :=
  [linearEvent pc sp, linearEvent (pc + 4#64) sp, linearEvent (pc + 8#64) sp,
   linearEvent (pc + 12#64) sp, linearEvent (pc + 16#64) sp]

theorem gcm_arguments_trace (s : State) :
    decodedEvents gcmArguments s = gcmArgsTrace s.pc s.sp := by
  simp (config := {decide := true}) [gcmArguments, gcmArgsTrace, linearEvent, decodedEvents,
    instructionObservation, dataAccesses, Crypto.ChaCha20.ARM64.execute, execInstWithSvc,
    execAddSubImm, evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64, State.readReg64,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, BitVec.add_assoc]

theorem branch_trace (target : BitVec 64) (s : State) :
    instructionObservation (.bl (target - s.pc)) s = ⟨s.pc, target, s.sp, s.sp, []⟩ := by
  unfold instructionObservation
  rw [show execInstWithSvc noSyscalls (.bl (target - s.pc)) s =
    (s.writeReg64 .lr (s.pc + 4#64)).setPC target from branch_link_effect target s]
  rfl

theorem leave_trace (s : State) (link : BitVec 64)
    (aligned : ((s.sp + 1312#64) &&& 15#64) = 0#64)
    (reads : ∀ i : Fin 12, s.mem.canRead (s.sp + 1312#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (savedLink : s.mem.read64 (s.sp + 1312#64 + 8#64) = link) :
    decodedEvents leaveInstructions s = ctrFrameLeaveEvents s.pc s.sp link 1312#12 :=
  ctr_frame_leave_events s 1312#12 link (beq_iff_eq.mpr aligned) reads savedLink

end Discv5.MessageDecrypt.ARM64
