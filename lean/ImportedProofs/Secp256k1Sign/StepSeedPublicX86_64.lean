import ImportedProofs.Secp256k1Sign.StepSeedRunX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

variable {l : LinkLayout} {base : Word} {s t u v : Cpu}

theorem BeforeReseed.public (left : BeforeReseed base s t (now s))
    (right : BeforeReseed base u v (now u))
    (node : s.regs.rbx = u.regs.rbx)
    (tick : s.regs.rbp = u.regs.rbp) (stack : s.regs.rsp = u.regs.rsp) :
    Discv5.Reseed.X86_64.PublicInputs (seedEntry l base t) (seedEntry l base v) := by
  constructor
  · exact left.state.trans (node.trans right.state.symm)
  · exact left.entropy.trans ((congrArg (· + 8) tick).trans right.entropy.symm)
  · exact congrArg (· - 8) (left.stack.trans (stack.trans right.stack.symm))
  · exact (Discv5.Bucket.X86_64.read_write_word t.mem (t.regs.rsp-8) (base+586)).trans
      (Discv5.Bucket.X86_64.read_write_word v.mem (v.regs.rsp-8) (base+586)).symm

end Discv5.Step.X86_64
