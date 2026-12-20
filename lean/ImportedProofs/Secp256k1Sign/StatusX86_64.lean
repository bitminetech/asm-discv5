import ImportedProofs.Secp256k1Sign.PathX86_64

namespace Discv5.IDSign.X86_64
open Discv5.Imported.Secp256k1Sign.Supplier
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000

open X86

def checkStatus : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 4), 4⟩
def skipInvalid : Instr := ⟨.jcc .ne 5, 2⟩
def invalid : Instr := ⟨.mov .d (.reg .rax) (.imm 2), 5⟩

theorem status_decoded (layout : LinkLayout) :
    [142,146,148].map (decodeAt layout) = [some checkStatus,some skipInvalid,some invalid] := by
  cases layout <;> decide +kernel

def translate (s : Cpu) : Cpu :=
  let t := step skipInvalid (step checkStatus s)
  if s.regs.get .rax = 4#64 then step invalid t else t

theorem status_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 11#64) = true) :
    translate s = {s with
      rip := s.rip + 11#64
      flags := Flags.sub .q (s.regs.get .rax) 4 s.flags
      regs := s.regs.set .rax (remap (s.regs.get .rax))} := by
  let t := {s with rip := s.rip + 4#64, flags := Flags.sub .q (s.regs.get .rax) 4 s.flags}
  have cmp : step checkStatus s = t := by
    rw [checkStatus,step_cmp_reg_imm .q .rax 4 live]
    simp [t,Cpu.getReg,Value.trunc_q]
  have z : t.flags.zf = (s.regs.get .rax == 4#64) := by
    change (Value.trunc .q (Value.trunc .q (s.regs.get .rax - 4#64)) == 0#64) = _
    simp only [Value.trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    bv_omega
  unfold translate
  rw [cmp]
  by_cases h : s.regs.get .rax = 4#64
  · have next : step skipInvalid t = {t with rip := s.rip + 6#64} := by
      simp [skipInvalid,step,Cpu.stopped,show t.ms = none from live,Cc.eval,z,h,Cpu.setRip]
      simp [t,BitVec.add_assoc]
    simp only [next,if_pos h,remap]
    rw [invalid,step_mov_reg_imm .d .rax 2 (by exact live)]
    simp [t,Value.writeView,Value.trunc,BitVec.add_assoc]
    rfl
  · have same (r : Regs) : r.set .rax (r.get .rax) = r := by cases r; rfl
    simp only [remap,if_neg h,same]
    simp [skipInvalid,step,Cpu.stopped,show t.ms = none from live,Cc.eval,z,h,Cpu.setRipChecked]
    simp [t,BitVec.add_assoc,target,live]

open Crypto.Secp256k1.Sign.X86_64
open Discv5.Imported.Secp256k1Sign.Supplier.X86_64 (Ready answer)

theorem translated_answer {fast os base} {c : Call fast os base} {x : Input}
    {env events out} (input : Ready c x) (run : c.Execution env events out)
    (target : canonical (out.rip + 11#64) = true) :
    (translate out).regs.get .rax = BitVec.ofNat 64 (status (reference x)) ∧
    Writes (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView (translate out).mem)
      (c.cpu.regs.get .rdx) (out.regs.get .rax) (reference x) := by
  have h := answer (c := c) (x := x) (AtSigner.bound input) run
  rw [status_effect _ run.2.2.1.live target]
  exact ⟨h.code,h⟩

end Discv5.IDSign.X86_64
