import ImportedProofs.Secp256k1Sign.WhoOperandsRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations scalarTrace)

set_option maxRecDepth 52000
set_option maxHeartbeats 8500000

def Segment.SameInputs (s t : CPU) : Segment → Prop
  | .findRequest | .exit => s.reg 2 = t.reg 2
  | .pending => s.reg 10 = t.reg 10
  | .drawKey | .encode => s.reg 26 = t.reg 26
  | .drawIV => s.reg 10 = t.reg 10 ∧ s.reg 19 = t.reg 19
  | .attach => s.reg 19 = t.reg 19 ∧ s.reg 26 = t.reg 26 ∧ s.reg 18 = t.reg 18
  | .copyRecord => s.reg 18 = t.reg 18 ∧ s.reg 19 = t.reg 19
  | .resend => s.reg 9 = t.reg 9 ∧ s.reg 26 = t.reg 26
  | _ => True

theorem Segment.public (b : Segment) (l : LinkLayout) {s t : CPU} (pc : s.pc = t.pc)
    (same : b.SameInputs s t) :
    wrapperObservations s (block l b.part) = wrapperObservations t (block l b.part) := by
  rw [b.observed,b.observed]
  cases b <;> simp (config := {decide := true}) [SameInputs,CPU.reg] at same
  all_goals
    simp_all (config := {decide := true}) [scalarTrace,ops,
      prepare,foundTest,pendingTest,drawArgs,publicArgs,
      keyTest,copyLocalArgs,copyRemoteArgs,deriveArgs,derivedTest,
      signArgs,signedTest,copyPointArgs,installArgs,copyIdArgs,
      storeCounterArgs,attachArgs,copyRecordArgs,messageArgs,encodeArgs,
      encodedTest,sendArgs,copyNonceArgs,resendArgs,RecordChange.RISCV64.exitOps,
      sequenceTest,saves,savedRegs,arguments,RecordChange.RISCV64.savedRegs,
      Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg,CPU.write]

end Discv5.OnWhoareyou.RISCV64
