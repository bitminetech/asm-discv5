import ImportedProofs.Secp256k1Sign.InitClockX86_64
import ImportedProofs.Secp256k1Sign.InitLimitInput

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

set_option maxRecDepth 36000
set_option maxHeartbeats 3500000

theorem above (a b : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b < a) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Flags.fromResult,Flags.subResult,Value.isZero,
    Value.uval,Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem nonzero (a : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a 0 f) = decide (a ≠ 0) := by
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp

theorem cmov_effect {s : Cpu} (live : s.ms = none) :
    step ⟨.cmov .a .q .rax (.reg .rcx),4⟩ s =
      {s with
       regs := s.regs.set .rax (if Cc.a.eval s.flags then s.regs.get .rcx else s.regs.get .rax),
       rip := s.rip + 4#64} := by
  simp [step,Cpu.stopped,live,Cpu.setReg,Cpu.getReg,Cpu.setRip,Cpu.readOperand,Value.trunc_q,Value.writeView_q]

theorem clamp_effect (s : Cpu) (live : s.ms = none) :
    execute [⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩,⟨.cmov .a .q .rax (.reg .rcx),4⟩] s =
      {s with
       regs := s.regs.set .rax (clamp (s.regs.get .rax) (s.regs.get .rcx)),
       rip := s.rip + 7#64, flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags} := by
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [step_cmp_reg_reg .q .rax .rcx live,cmov_effect (by exact live)]
  simp [Cpu.getReg,Value.trunc_q,above,clamp,BitVec.add_assoc]

end Discv5.Init.X86_64
