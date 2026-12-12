import ImportedProofs.Discv5PacketDecode.ARM64.Return
import Proofs.AES128CTR.ARM64TraceFrames

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem enteredState enter_code)
open Crypto.AES128CTR.ARM64 (ctrFrameEnterEvents ctrFrameLeaveEvents ctr_frame_enter_events ctr_frame_leave_events)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def setupTrace (pc sp packet : Addr) : List InstructionObservation :=
  let stack := sp - 1136#64
  ctrFrameEnterEvents pc sp 1040#12 ++
    [⟨pc + 32#64, pc + 36#64, stack, stack, []⟩,
     ⟨pc + 36#64, pc + 40#64, stack, stack, []⟩,
     ⟨pc + 40#64, pc + 44#64, stack, stack, []⟩,
     ⟨pc + 44#64, pc + 48#64, stack, stack, []⟩,
     ⟨pc + 48#64, pc + 52#64, stack, stack, [⟨false, packet + 16#64, 8⟩]⟩]

theorem setup_trace (s : State) (aligned : s.spAligned = true)
    (saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readable : (frameMem s 96#64).canRead (s.readReg64 .x0 + 16#64) 8 = true) :
    decodedEvents setupOps s = setupTrace s.pc s.sp (s.readReg64 .x0) := by
  change decodedEvents (Crypto.Poly1305.ARM64.callerEnter 1040#12 ++ _) s = _
  rw [decodedEvents_append, ctr_frame_enter_events _ _ aligned saveAligned writable]
  unfold setupTrace
  congr 1
  rw [Crypto.Poly1305.ARM64.callerEnter, Crypto.Poly1305.ARM64.run_append, enter_code _ _ aligned saveAligned writable]
  rw [show runDecoded [Crypto.Poly1305.ARM64.subImm .sp .sp 1040#12]
      (enteredState s 96#64) = Crypto.Poly1305.ARM64.reserveLocals (enteredState s 96#64) 1040#12 from
    Crypto.Poly1305.ARM64.reserve_locals _ _]
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at readable
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, execMoveWide, execLdr, checkRegSPAligned, checkAddrSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, State.readReg64, State.readReg, State.writeReg64,
    State.writeReg, State.setPC, State.advancePC, RegFile.read, RegFile.write, State.setMem,
    Crypto.Poly1305.ARM64.reserveLocals, enteredState, BitVec.add_assoc, BitVec.sub_sub, readable]

theorem leave_trace (s : State) (link : Addr) (aligned : (restoreBase s).spAligned = true)
    (reads : ∀ i : Fin 12, s.mem.canRead (s.sp + 1040#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (savedLink : s.mem.read64 (s.sp + 1040#64 + 8#64) = link) :
    decodedEvents leaveOps s = ctrFrameLeaveEvents s.pc s.sp link 1040#12 :=
  ctr_frame_leave_events s 1040#12 link aligned reads savedLink

end Discv5.PacketDecode.ARM64
