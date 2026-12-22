import ImportedProofs.Secp256k1Sign.StepSeedRunRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

variable {l : LinkLayout} {base : Word} {s t u v : CPU}

theorem BeforeReseed.public (left : BeforeReseed base s t (now s))
    (right : BeforeReseed base u v (now u))
    (node : s.reg 9 = u.reg 9) (tick : s.reg 18 = u.reg 18) (stack : s.reg 2 = u.reg 2) :
    Discv5.Reseed.RISCV64.SameReseedPublic (seedEntry l base t) (seedEntry l base v) := by
  have state := left.state.trans (node.trans right.state.symm)
  have entropy := left.entropy.trans ((congrArg (· + 8) tick).trans right.entropy.symm)
  have sp := left.stack.trans (stack.trans right.stack.symm)
  constructor
  · simpa [seedEntry,entryState,CPU.reg,CPU.put] using state
  · simpa [seedEntry,entryState,CPU.reg,CPU.put] using entropy
  · simpa [seedEntry,entryState,CPU.reg,CPU.put] using sp
  · simp [seedEntry,entryState,CPU.reg,CPU.put,CPU.advance,left.pc,right.pc]

end Discv5.Step.RISCV64
