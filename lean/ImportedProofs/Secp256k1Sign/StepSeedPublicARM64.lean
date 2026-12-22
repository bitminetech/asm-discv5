import ImportedProofs.Secp256k1Sign.StepSeedRunARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

variable {l : LinkLayout} {base : Word} {s t u v : State}

theorem BeforeReseed.public (left : BeforeReseed base s t (now s))
    (right : BeforeReseed base u v (now u))
    (node : s.readReg64 .x19 = u.readReg64 .x19)
    (tick : s.readReg64 .x20 = u.readReg64 .x20) (stack : s.sp = u.sp) :
    Discv5.Reseed.ARM64.PublicEntry (seedEntry l base t) (seedEntry l base v) := by
  constructor
  · exact left.state.trans (node.trans right.state.symm)
  · exact left.entropy.trans ((congrArg (· + 8) tick).trans right.entropy.symm)
  · exact left.stack.trans (stack.trans right.stack.symm)
  · exact congrArg (· + 4) (left.pc.trans right.pc.symm)

end Discv5.Step.ARM64
