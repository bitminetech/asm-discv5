import ImportedProofs.Secp256k1Sign.StepSizeCodeX86_64
import ImportedProofs.Secp256k1Sign.StepSelectX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

theorem after_test (t : Tag) : sizeOffset t = bodyOffset (some t) := by cases t <;> rfl

theorem minimum_effect (s : Cpu) (base : Word) (t : Tag)
    (pc : s.rip = base + BitVec.ofNat 64 (bodyOffset (some t)))
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let u := execute (minimumCode t) s
    u.rip = base + (if s.regs.rdx.toNat < t.minimum then 710 else BitVec.ofNat 64 (fieldOffset t)) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  let n := BitVec.ofNat 64 t.minimum
  let u := {s with rip := s.rip + 4, flags := Flags.sub .q s.regs.rdx n s.flags}
  have cmp : step ⟨.bin .cmp .q (.reg .rdx) (.imm n),4⟩ s = u := by
    rw [step_cmp_reg_imm _ _ _ live]
    simp [u,Cpu.getReg,Regs.get]
  have ip : u.rip + 6 = base + BitVec.ofNat 64 (fieldOffset t) := by
    change s.rip + 4 + 6 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    cases t <;> rfl
  have dst : BitVec.ofNat 64 (fieldOffset t) + shortDelta t = 710 := by cases t <;> rfl
  have cond : Cc.b.eval u.flags = decide (s.regs.rdx.toNat < t.minimum) := by
    change Cc.b.eval (Flags.sub .q s.regs.rdx n s.flags) = _
    rw [below]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,show n.toNat = t.minimum by cases t <;> rfl]
  change (let v := step ⟨.jcc .b (shortDelta t),6⟩ (step ⟨.bin .cmp .q (.reg .rdx) (.imm n),4⟩ s)
          v.rip = _ ∧ v.regs = _ ∧ v.ms = none ∧ v.flags.df = _ ∧ v.mem = _)
  rw [cmp,branch_effect u base _ _ .b _ ip dst live target cond]
  exact ⟨rfl,rfl,live,rfl,rfl⟩

theorem finish_effect (s : Cpu) (base : Word) (t : Tag) (simple : t = .lookup ∨ t = .opened)
    (pc : s.rip = base + BitVec.ofNat 64 (fieldOffset t))
    (live : s.ms = none) (target : canonical (base+478) = true) :
    step (finishSimple t) s = s.setRip (base+478) := by
  rcases simple with rfl | rfl
  · have dst : s.rip + BitVec.ofNat 64 5 + 200 = base+478 := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    simp only [finishSimple]
    rw [step_jmp_rel _ live (dst.symm ▸ target),dst]
    rfl
  · have dst : s.rip + BitVec.ofNat 64 2 + 30 = base+478 := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    simp only [finishSimple]
    rw [step_jmp_rel _ live (dst.symm ▸ target),dst]
    rfl

def simpleCode (t : Tag) (n : Nat) :=
  minimumCode t ++ if n < t.minimum then [] else [finishSimple t]

theorem simple_effect (s : Cpu) (base : Word) (t : Tag) (simple : t = .lookup ∨ t = .opened)
    (pc : s.rip = base + BitVec.ofNat 64 (bodyOffset (some t)))
    (live : s.ms = none) (target : canonical (base+710) = true) (more : canonical (base+478) = true) :
    let u := execute (simpleCode t s.regs.rdx.toNat) s
    u.rip = base + (if s.regs.rdx.toNat < t.minimum then 710 else 478) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  obtain ⟨ip,r,on,df,m⟩ := minimum_effect s base t pc live target
  rw [simpleCode,execute_append]
  split
  next bad =>
    rw [if_pos bad] at ip
    exact ⟨ip,r,on,df,m⟩
  next enough =>
    rw [if_neg enough] at ip
    rw [show execute [finishSimple t] (execute (minimumCode t) s) = _
      from finish_effect _ base t simple ip on more]
    exact ⟨rfl,r,on,df,m⟩

end Discv5.Step.X86_64
