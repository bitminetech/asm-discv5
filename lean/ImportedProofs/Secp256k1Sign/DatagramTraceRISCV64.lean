import ImportedProofs.Secp256k1Sign.DatagramOperandsRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations scalarTrace)

set_option maxRecDepth 52000
set_option maxHeartbeats 8500000

def Segment.SameInputs (s t : CPU) : Segment → Prop
  | .entry | .exit => s.reg 2 = t.reg 2
  | .family | .clear | .decode | .message => s.reg 26 = t.reg 26
  | .packet => s.reg 9 = t.reg 9 ∧ s.reg 26 = t.reg 26
  | _ => True

theorem Segment.public (b : Segment) (l : LinkLayout) {s t : CPU} (pc : s.pc = t.pc)
    (same : b.SameInputs s t) :
    wrapperObservations s (block l b.part) = wrapperObservations t (block l b.part) := by
  rw [b.observed,b.observed]
  cases b <;> simp (config := {decide := true}) [SameInputs,CPU.reg] at same
  all_goals
    simp_all (config := {decide := true}) [scalarTrace,ops,
      prepare,familyTest,OnDatagram.RISCV64.clear,packetArgs,decodeArgs,statusTest,resetArgs,skipMessage,
      testChallenge,skipChallenge,RecordChange.RISCV64.exitOps,saves,savedRegs,arguments,RecordChange.RISCV64.savedRegs,
      Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg,CPU.write]

end Discv5.OnDatagram.RISCV64
