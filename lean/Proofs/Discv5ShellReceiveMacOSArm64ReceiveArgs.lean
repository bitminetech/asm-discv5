import Proofs.Discv5ShellReceiveMacOSArm64Blocks
import Proofs.Discv5ShellReceiveMacOSArm64Segment
import Proofs.Discv5ShellReceiveMacOSArm64Native

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

def prepareDatagram : List Instr :=
  [.moveWide .W32 .MOVZ (.gpr 9) 128 0, .str .W32 (.gpr 9) (.Offset .sp 192),
   .ldr .W64 .X64 false .x0 (.Offset (.gpr 19) 0),
   .addSubImm .W64 .ADD .x1 (.gpr 21) 56 false, .moveWide .W64 .MOVZ .x2 1280 0,
   .moveWide .W32 .MOVZ (.gpr 3) 128 0,
   .addSubImm .W64 .ADD (.gpr 4) .sp 64 false,
   .addSubImm .W64 .ADD (.gpr 5) .sp 192 false]

theorem datagram_image : ((Linked.words.drop (720 / 4)).take 8).map decode =
    prepareDatagram.map some := by decide +kernel

def senderLength (s : State) : State := (s.writeReg32 (.gpr 9) 128).advancePC
def senderLengthStore (s : State) : State :=
  ((senderLength s).setMem (s.mem.write32 (s.sp + 192) 128)).advancePC
def readSocket (s : State) : State :=
  let t := senderLengthStore s
  (t.writeReg64 .x0 (t.mem.read64 (t.readReg64 (.gpr 19)))).advancePC

theorem receive_arguments (base : Address) (s : State)
    (aligned : s.spAligned = true) (writeLen : s.mem.canWrite (s.sp + 192) 4 = true)
    (readFd : (senderLengthStore s).mem.canRead (s.readReg64 (.gpr 19)) 8 = true) :
    let t := prepareDatagram.foldl (fun t ins => (linkedProgram base).evalInst ins t) s
    t.pc = s.pc + 32 ∧ t.mem = s.mem.write32 (s.sp + 192) 128 ∧
      request (.common .receive) t = .common (.datagram
        (UInt32.ofBitVec ((senderLengthStore s).mem.read64 (s.readReg64 (.gpr 19)) |>.truncate 32))
        (s.readReg64 (.gpr 21) + 56) 1280 128 (s.sp + 64) (s.sp + 192)) := by
  have a : (linkedProgram base).evalInst (.moveWide .W32 .MOVZ (.gpr 9) 128 0) s =
      senderLength s := rfl
  have b : (linkedProgram base).evalInst (.str .W32 (.gpr 9) (.Offset .sp 192))
      (senderLength s) = senderLengthStore s := localStore base _ _ _ _ aligned writeLen
  have c : (linkedProgram base).evalInst (.ldr .W64 .X64 false .x0 (.Offset (.gpr 19) 0))
      (senderLengthStore s) = readSocket s := by
    change (if !((senderLengthStore s).mem.canRead
        ((senderLengthStore s).readReg64 (.gpr 19) + 0#64) 8) then _ else _) = _
    rw [BitVec.add_zero]
    rw [show (senderLengthStore s).readReg64 (.gpr 19) = s.readReg64 (.gpr 19) by rfl, readFd]
    change (((senderLengthStore s).writeReg64 .x0
      ((senderLengthStore s).mem.read64 ((senderLengthStore s).readReg64 (.gpr 19) + 0#64))).advancePC) = _
    rw [BitVec.add_zero]
    rfl
  simp only [prepareDatagram, List.foldl_cons, List.foldl_nil, a, b, c]
  have add (t : State) (destination source : Reg) (imm : BitVec 12) :
      (linkedProgram base).evalInst (.addSubImm .W64 .ADD destination source imm false) t =
        (t.writeReg64 destination (t.readReg64 source + imm.zeroExtend 64)).advancePC :=
    addImmediate base t destination source imm
  rw [add, add, add]
  have len (t : State) : (linkedProgram base).evalInst (.moveWide .W64 .MOVZ .x2 1280 0) t =
      (t.writeReg64 .x2 1280).advancePC := rfl
  have flags (t : State) : (linkedProgram base).evalInst (.moveWide .W32 .MOVZ (.gpr 3) 128 0) t =
      (t.writeReg32 (.gpr 3) 128).advancePC := rfl
  rw [len, flags]
  simp [readSocket, senderLengthStore, senderLength, request, State.setMem, State.advancePC,
    State.readReg64, State.writeReg64, State.writeReg32, RegFile.read, RegFile.write,
    BitVec.add_assoc, BitVec.reduceAdd]
  all_goals rfl

end Discv5.ShellReceive.MacOS.ARM64
