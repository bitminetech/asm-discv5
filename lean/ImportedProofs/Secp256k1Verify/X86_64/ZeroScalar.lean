import ImportedProofs.Secp256k1Verify.X86_64.LoadBE

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.ModAdd (Words)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def join (r : GPR) : Instr := ⟨.bin .or .q (.reg .rcx) (.reg r), 3⟩
def testScalar : List Instr := [move .rcx .r8, join .r9, join .r10, join .r11]
def branchZero (rel : Val) : Instr := ⟨.jcc .e rel, 6⟩

theorem zero_r_site : checkPath 0x56 (testScalar ++ [branchZero 0x3eb#64]) = true := by decide +kernel
theorem zero_s_site : checkPath 0xc5 (testScalar ++ [branchZero 0x37c#64]) = true := by decide +kernel

private theorem join_effect (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (join r) s = {s with
      regs := s.regs.set .rcx (s.regs.get .rcx ||| s.regs.get r),
      flags := Flags.logic .q (s.regs.get .rcx ||| s.regs.get r) s.oracle.draw.1 s.flags,
      oracle := s.oracle.draw.2, rip := s.rip + 3#64} := by
  rw [join, step_or_reg_op .q .rcx false (.reg r) (show Live s from live) rfl]
  simp [Cpu.readOperand, Cpu.getReg, Value.trunc_q, Value.writeView_q]
  rfl

private theorem zero_words (w : Words) :
    ((w.low ||| w.midLow) ||| w.midHigh) ||| w.high = 0#64 ↔ w.value = 0 := by
  simp only [BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
    simp [Words.value, a,b,c,d]
  · intro h
    unfold Words.value at h
    simp only [Crypto.P256.ModAdd.B] at h
    have first : w.low.toNat = 0 := by omega
    have second : w.midLow.toNat = 0 := by omega
    have third : w.midHigh.toNat = 0 := by omega
    have fourth : w.high.toNat = 0 := by omega
    exact ⟨⟨⟨BitVec.eq_of_toNat_eq first, BitVec.eq_of_toNat_eq second⟩,
      BitVec.eq_of_toNat_eq third⟩, BitVec.eq_of_toNat_eq fourth⟩

structure Tested (s t : Cpu) : Prop where
  flag : t.flags.zf = decide ((words s).value = 0)
  pc : t.rip = s.rip + 12#64
  memory : t.mem = s.mem
  live : t.ms = s.ms
  registers : ∀ r, r ≠ .rcx → t.regs.get r = s.regs.get r

set_option linter.unusedSimpArgs false in
theorem test_scalar (s : Cpu) (live : s.ms = none) : Tested s (execute testScalar s) := by
  simp only [testScalar, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rcx .r8 live]
  rw [join_effect _ .r9 (by exact live)]
  rw [join_effect _ .r10 (by exact live)]
  rw [join_effect _ .r11 (by exact live)]
  constructor
  · simp only [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r9),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r10),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r11),
      Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact zero_words (words s)
  · simp only [BitVec.add_assoc]; rfl
  · rfl
  · rfl
  · intro r h
    simp [Regs.get_set_ne, Ne.symm h]

theorem branch_zero_effect (s : Cpu) (rel : Val) (live : s.ms = none)
    (target : canonical (s.rip + 6#64 + rel) = true) :
    step (branchZero rel) s = {s with rip := s.rip + 6#64 + (if s.flags.zf then rel else 0#64)} := by
  rw [branchZero, step_jcc _ _ live (fun _ => target)]
  cases flag : s.flags.zf <;> simp [Cc.eval, flag]

end Discv5.Imported.Secp256k1Verify.X86_64
