import ImportedProofs.Secp256k1Sign.WhoSegmentRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations scalarTrace)

set_option maxRecDepth 52000
set_option maxHeartbeats 8500000

def Segment.operands (s : CPU) : Segment → List Access
  | .findRequest => savedRegs.map fun (_,i) => Access.write (frameSP s + BitVec.ofNat 64 (i*8)) .double
  | .pending => [Access.read (s.reg 10 + 124) .byte]
  | .drawKey => [Access.read (s.reg 26 + 8) .double]
  | .drawIV => [Access.write (s.reg 10 + 104) .double,Access.write (s.reg 19 + 32) .double]
  | .attach => [Access.write (s.reg 19 + 216) .double,Access.write (s.reg 19 + 200) .double,
      Access.write (s.reg 19 + 208) .double,Access.read (s.reg 26 + 224) .double,
      Access.read (s.reg 18 + 104) .double]
  | .copyRecord => [Access.read (s.reg 18 + 184) .double,Access.write (s.reg 19 + 216) .double]
  | .encode => [Access.write (s.reg 26 + 6792) .double,Access.write (s.reg 26 + 6776) .double,
      Access.write (s.reg 26 + 6784) .double]
  | .resend => [Access.write (s.reg 9 + 124) .byte,Access.read (s.reg 26 + 24) .double,
      Access.write (s.reg 9 + 128) .double]
  | .exit => savedRegs.map fun (_,i) => Access.read (s.reg 2 + BitVec.ofNat 64 (i*8)) .double
  | _ => []

theorem Segment.data (b : Segment) (s : CPU) :
    Reseed.RISCV64.dataTrace b.ops s = b.operands s := by
  cases b <;>
    simp (config := {decide := true}) [ops,operands,Reseed.RISCV64.dataTrace,
      prepare,foundTest,pendingTest,drawArgs,publicArgs,
      keyTest,copyLocalArgs,copyRemoteArgs,deriveArgs,derivedTest,
      signArgs,signedTest,copyPointArgs,installArgs,copyIdArgs,
      storeCounterArgs,attachArgs,copyRecordArgs,messageArgs,encodeArgs,
      encodedTest,sendArgs,copyNonceArgs,resendArgs,RecordChange.RISCV64.exitOps,
      sequenceTest,saves,savedRegs,arguments,RecordChange.RISCV64.savedRegs,
      Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg,CPU.write,
      frameSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Discv5.OnWhoareyou.RISCV64
