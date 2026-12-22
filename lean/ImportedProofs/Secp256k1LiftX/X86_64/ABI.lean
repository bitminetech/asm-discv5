import Proofs.P256PointLoad.X86Native

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.X86_64 (savedReg)

def returnPC (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp)

structure Returned (s body out : Cpu) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = body.regs.get .rax
  memory : out.mem = body.mem
  live : out.ms = none

end Discv5.Imported.Secp256k1LiftX.X86_64
