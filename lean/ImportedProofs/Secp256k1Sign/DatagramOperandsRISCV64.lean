import ImportedProofs.Secp256k1Sign.DatagramSegmentRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations scalarTrace)

set_option maxRecDepth 52000
set_option maxHeartbeats 8500000

def Segment.operands (s : CPU) : Segment → List Access
  | .entry => savedRegs.map fun (_,i) => Access.write (frameSP s + BitVec.ofNat 64 (i*8)) .double
  | .family => [Access.read (s.reg 26 + 40) .double]
  | .clear => [Access.write (s.reg 26 + 52) .word,Access.write (s.reg 26 + 56) .double]
  | .packet => [Access.read (s.reg 9 + 48) .double,Access.write (s.reg 26 + 8096) .double,
      Access.write (s.reg 26 + 8080) .double,Access.write (s.reg 26 + 8088) .double,
      Access.read (s.reg 9 + 48) .double]
  | .decode => [Access.read (s.reg 26 + 8) .double]
  | .message => [Access.write (s.reg 26 + 5488) .double,Access.write (s.reg 26 + 5472) .double,
      Access.write (s.reg 26 + 5480) .double,Access.read (s.reg 26 + 168) .double]
  | .exit => savedRegs.map fun (_,i) => Access.read (s.reg 2 + BitVec.ofNat 64 (i*8)) .double
  | _ => []

theorem Segment.data (b : Segment) (s : CPU) :
    Reseed.RISCV64.dataTrace b.ops s = b.operands s := by
  cases b <;>
    simp (config := {decide := true}) [ops,operands,Reseed.RISCV64.dataTrace,
      prepare,familyTest,OnDatagram.RISCV64.clear,packetArgs,decodeArgs,statusTest,resetArgs,skipMessage,
      testChallenge,skipChallenge,RecordChange.RISCV64.exitOps,saves,savedRegs,arguments,RecordChange.RISCV64.savedRegs,
      Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg,CPU.write,
      frameSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Discv5.OnDatagram.RISCV64
