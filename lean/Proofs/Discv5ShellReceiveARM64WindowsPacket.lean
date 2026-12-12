import Models.Discv5ShellReceiveARM64WindowsReplay
import Proofs.Discv5ShellReceiveWindowsWords

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.WindowsWait (roundedPacket)

private abbrev r : BitVec 5 → Reg := .gpr

private def addHeader : Instr := .addSubImm .W64 .ADD (r 9) (r 22) 63 false
private def roundHeader : Instr := .logicalImm .W64 .AND (r 9) (r 9) 0xfffffffffffffff8

theorem packetSizeDecode :
    ((words.drop 46).take 2).map decode = [addHeader, roundHeader].map some := by
  decide +kernel

def calculatePacketSize (base : Address) (s : State) : State :=
  let p := program base
  p.evalInst roundHeader (p.evalInst addHeader s)

theorem calculate_packet_size (base : Address) (s : State) :
    (calculatePacketSize base s).readReg64 (r 9) = roundedPacket (s.readReg64 (r 22)) := by
  simp [calculatePacketSize, addHeader, roundHeader, roundedPacket, Program.evalInst,
    execInstWithSvc, execAddSubImm, execLogicalImm, evalAddSub, evalLogical, AddWithCarry64,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    RegFile.read, RegFile.write, State.advancePC]
  bv_decide

end Discv5.ShellReceive.ARM64.Windows
