import ImportedProofs.Discv5SendWhoareyouX86_64.SendEntry

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (read64_write64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.X86_64 (read_word_congr)

set_option maxRecDepth 16384

attribute [local irreducible] Mem.readSize Mem.writeSize Fragment.run

def Spills (original : Cpu) (m : Mem) : Prop :=
  m.readSize .q (original.regs.rsp - 8#64) = original.regs.rbx ∧
  m.readSize .q (original.regs.rsp - 16#64) = original.regs.rbp ∧
  m.readSize .q (original.regs.rsp - 24#64) = original.regs.r12 ∧
  m.readSize .q (original.regs.rsp - 32#64) = original.regs.r13 ∧
  m.readSize .q (original.regs.rsp - 40#64) = original.regs.r14 ∧
  m.readSize .q (original.regs.rsp - 48#64) = original.regs.r15

theorem saved_words (s : Cpu) : Spills s (savedMemory s) := by
  let base := s.regs.rsp - 48#64
  let p (n : Nat) := base + BitVec.ofNat 64 n
  have p0 : p 0 = s.regs.rsp - 48#64 := by simp [p, base]
  have p8 : p 8 = s.regs.rsp - 40#64 := by simp [p, base, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have p16 : p 16 = s.regs.rsp - 32#64 := by simp [p, base, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have p24 : p 24 = s.regs.rsp - 24#64 := by simp [p, base, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have p32 : p 32 = s.regs.rsp - 16#64 := by simp [p, base, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have p40 : p 40 = s.regs.rsp - 8#64 := by simp [p, base, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  change Spills s (((((s.mem.writeSize .q (s.regs.rsp - 8#64) s.regs.rbx).writeSize .q
    (s.regs.rsp - 16#64) s.regs.rbp).writeSize .q (s.regs.rsp - 24#64) s.regs.r12).writeSize .q
    (s.regs.rsp - 32#64) s.regs.r13).writeSize .q (s.regs.rsp - 40#64) s.regs.r14
    |>.writeSize .q (s.regs.rsp - 48#64) s.regs.r15)
  unfold Spills
  rw [← p0, ← p8, ← p16, ← p24, ← p32, ← p40]
  have outside (m : Mem) (v : Val) (a b : Nat) (al : a + 8 ≤ 2^64) (bl : b + 8 ≤ 2^64)
      (separate : a + 8 ≤ b ∨ b + 8 ≤ a) :
      (m.writeSize .q (p b) v).readSize .q (p a) = m.readSize .q (p a) :=
    other_word m base v a b al bl separate
  have same (m : Mem) (v : Val) (a : Nat) :
      (m.writeSize .q (p a) v).readSize .q (p a) = v := read64_write64 _ _ _
  exact ⟨by
    rw [outside _ _ 40 0 (by decide) (by decide) (by decide), outside _ _ 40 8 (by decide) (by decide) (by decide),
      outside _ _ 40 16 (by decide) (by decide) (by decide), outside _ _ 40 24 (by decide) (by decide) (by decide),
      outside _ _ 40 32 (by decide) (by decide) (by decide), same],
    by rw [outside _ _ 32 0 (by decide) (by decide) (by decide), outside _ _ 32 8 (by decide) (by decide) (by decide),
      outside _ _ 32 16 (by decide) (by decide) (by decide), outside _ _ 32 24 (by decide) (by decide) (by decide), same],
    by rw [outside _ _ 24 0 (by decide) (by decide) (by decide), outside _ _ 24 8 (by decide) (by decide) (by decide),
      outside _ _ 24 16 (by decide) (by decide) (by decide), same],
    by rw [outside _ _ 16 0 (by decide) (by decide) (by decide), outside _ _ 16 8 (by decide) (by decide) (by decide), same],
    by rw [outside _ _ 8 0 (by decide) (by decide) (by decide), same],
    by rw [same]⟩

theorem finish {original s : Cpu} (live : s.ms = none)
    (sp : s.regs.rsp = original.regs.rsp - 56#64) (spills : Spills original s.mem)
    (link : s.mem.readSize .q original.regs.rsp = original.mem.readSize .q original.regs.rsp)
    (canonicalLink : canonical (original.mem.readSize .q original.regs.rsp) = true) :
    let out := Fragment.leave.run s
    out.ms = none ∧ out.mem = s.mem ∧
      out.rip = original.mem.readSize .q original.regs.rsp ∧ out.regs.rsp = original.regs.rsp + 8#64 ∧
      out.regs.rbx = original.regs.rbx ∧ out.regs.rbp = original.regs.rbp ∧
      out.regs.r12 = original.regs.r12 ∧ out.regs.r13 = original.regs.r13 ∧
      out.regs.r14 = original.regs.r14 ∧ out.regs.r15 = original.regs.r15 := by
  have ready : canonical (s.mem.readSize .q (s.regs.get .rsp + 56#64)) = true := by
    change canonical (s.mem.readSize .q (s.regs.rsp + 56#64)) = true
    rw [sp, BitVec.sub_add_cancel, link]
    exact canonicalLink
  have result := leave_registers s live ready
  change _ ∧ _ ∧ (Fragment.leave.run s).rip = s.mem.readSize .q (s.regs.rsp + 56#64) ∧
    (Fragment.leave.run s).regs.rsp = s.regs.rsp + 64#64 ∧
    (Fragment.leave.run s).regs.rbx = s.mem.readSize .q (s.regs.rsp + 48#64) ∧
    (Fragment.leave.run s).regs.rbp = s.mem.readSize .q (s.regs.rsp + 40#64) ∧
    (Fragment.leave.run s).regs.r12 = s.mem.readSize .q (s.regs.rsp + 32#64) ∧
    (Fragment.leave.run s).regs.r13 = s.mem.readSize .q (s.regs.rsp + 24#64) ∧
    (Fragment.leave.run s).regs.r14 = s.mem.readSize .q (s.regs.rsp + 16#64) ∧
    (Fragment.leave.run s).regs.r15 = s.mem.readSize .q (s.regs.rsp + 8#64) at result
  simp [sp, link, BitVec.sub_eq_add_neg, BitVec.add_assoc] at result
  rcases result with ⟨running, mem, pc, rsp, rbx, rbp, r12, r13, r14, r15⟩
  rcases spills with ⟨spillBX, spillBP, spill12, spill13, spill14, spill15⟩
  refine ⟨running, mem, pc, rsp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rbx]
    simpa [BitVec.sub_eq_add_neg] using spillBX
  · rw [rbp]
    simpa [BitVec.sub_eq_add_neg] using spillBP
  · rw [r12]
    simpa [BitVec.sub_eq_add_neg] using spill12
  · rw [r13]
    simpa [BitVec.sub_eq_add_neg] using spill13
  · rw [r14]
    simpa [BitVec.sub_eq_add_neg] using spill14
  · rw [r15]
    simpa [BitVec.sub_eq_add_neg] using spill15


end Discv5.SendWhoareyou.X86_64
