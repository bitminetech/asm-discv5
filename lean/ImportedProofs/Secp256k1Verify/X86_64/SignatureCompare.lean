import ImportedProofs.Secp256k1Verify.X86_64.ZeroScalar
import Proofs.P256PointLoad.X86Compare

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

def compareSWord (carried : Bool) (reg : GPR) (off : Val) : List Instr :=
  [loadWord .rax .rdx off (if carried then 4 else 3),
    ⟨.bin (if carried then .sbb else .sub) .q (.reg .rax) (.reg reg), 3⟩]

def compareSBound : List Instr :=
  compareSWord false .r8 0 ++ compareSWord true .r9 8 ++ compareSWord true .r10 16 ++ compareSWord true .r11 24

def halfOrderWordsAt (s : Cpu) : Words :=
  let base := s.regs.get .rdx
  ⟨s.mem.readSize .q base, s.mem.readSize .q (base + 8#64), s.mem.readSize .q (base + 16#64),
    s.mem.readSize .q (base + 24#64)⟩

structure WordHalfComparison (carried : Bool) (reg : GPR) (off : Val) (s t : Cpu) : Prop where
  borrow : t.flags.cf = (subWord (s.mem.readSize .q (s.regs.get .rdx + off)) (s.regs.get reg)
    (carried && s.flags.cf)).2
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + (if carried then 7 else 6)

theorem word_compare (carried : Bool) (reg : GPR) (off : Val) (s : Cpu) (live : s.ms = none)
    (source : GPR.rax ≠ reg) :
    WordHalfComparison carried reg off s (execute (compareSWord carried reg off) s) := by
  cases carried <;> simp only [compareSWord, Bool.false_eq_true, if_false, if_true,
    execute, List.foldl_cons, List.foldl_nil]
  all_goals rw [load_word_effect _ .rax .rdx off _ live]
  · rw [step_sub_operand _ _ _ _ (by exact live) rfl]
    constructor <;> simp [Cpu.readOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Cpu.getReg, Regs.get_set_same, Regs.get_set_ne, source, sub_borrow,
      live, BitVec.add_assoc]
    intro r away
    simp [Regs.get_set_ne, Ne.symm away]
  · rw [step_sbb_operand _ _ _ _ (by exact live) rfl]
    constructor <;> simp [Cpu.readOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Cpu.getReg, Regs.get_set_same, Regs.get_set_ne, source, sbb_borrow,
      live, BitVec.add_assoc]
    intro r away
    simp [Regs.get_set_ne, Ne.symm away]

structure HalfComparison (s t : Cpu) : Prop where
  borrow : t.flags.cf = (subLimbs (halfOrderWordsAt s) (words s)).2
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 27#64
  live : t.ms = none

private def borrowAfter (s : Cpu) (reg : GPR) (off : Val) (incoming : Bool) : Bool :=
  (subWord (s.mem.readSize .q (s.regs.get .rdx + off)) (s.regs.get reg) incoming).2

private theorem borrow_rebase {carried reg off s t} (prior : WordHalfComparison carried reg off s t)
    (next : GPR) (offset : Val) (incoming : Bool) (preserved : next ≠ .rax) :
    borrowAfter t next offset incoming = borrowAfter s next offset incoming := by
  rw [borrowAfter, borrowAfter, prior.saved _ preserved, prior.saved .rdx (by decide), prior.memory]

private theorem compare_borrow (reg : GPR) (off : Val) (s : Cpu) (live : s.ms = none)
    (source : GPR.rax ≠ reg) :
    (execute (compareSWord true reg off) s).flags.cf = borrowAfter s reg off s.flags.cf := by
  simpa only [Bool.true_and] using (word_compare true reg off s live source).borrow

theorem compare_half_effect (s : Cpu) (live : s.ms = none) : HalfComparison s (execute compareSBound s) := by
  simp only [compareSBound, execute_append]
  let a := execute (compareSWord false .r8 0) s
  let b := execute (compareSWord true .r9 8) a
  let c := execute (compareSWord true .r10 16) b
  let t := execute (compareSWord true .r11 24) c
  change HalfComparison s t
  have first := word_compare false .r8 0 s live (by decide)
  have second := word_compare true .r9 8 a first.live (by decide)
  have third := word_compare true .r10 16 b second.live (by decide)
  have fourth := word_compare true .r11 24 c third.live (by decide)
  have aBorrow : a.flags.cf = borrowAfter s .r8 0 false := first.borrow
  have bBorrow : b.flags.cf = borrowAfter s .r9 8 (borrowAfter s .r8 0 false) := by
    rw [show b.flags.cf = borrowAfter a .r9 8 a.flags.cf from compare_borrow .r9 8 a first.live (by decide),
      borrow_rebase first .r9 8 _ (by decide), aBorrow]
  have cBorrow : c.flags.cf = borrowAfter s .r10 16 (borrowAfter s .r9 8 (borrowAfter s .r8 0 false)) := by
    rw [show c.flags.cf = borrowAfter b .r10 16 b.flags.cf from compare_borrow .r10 16 b second.live (by decide),
      borrow_rebase second .r10 16 _ (by decide), borrow_rebase first .r10 16 _ (by decide), bBorrow]
  refine ⟨?_, fourth.memory.trans (third.memory.trans (second.memory.trans first.memory)), ?_, ?_, fourth.live⟩
  · rw [show t.flags.cf = borrowAfter c .r11 24 c.flags.cf from compare_borrow .r11 24 c third.live (by decide),
      borrow_rebase third .r11 24 _ (by decide), borrow_rebase second .r11 24 _ (by decide),
      borrow_rebase first .r11 24 _ (by decide), cBorrow]
    simp only [borrowAfter, words, halfOrderWordsAt, subLimbs, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    rfl
  · intro r h
    exact (fourth.saved r h).trans ((third.saved r h).trans ((second.saved r h).trans (first.saved r h)))
  · rw [show t.rip = c.rip + 7#64 from fourth.pc, show c.rip = b.rip + 7#64 from third.pc,
      show b.rip = a.rip + 7#64 from second.pc, show a.rip = s.rip + 6#64 from first.pc]
    simp only [BitVec.add_assoc]
    rfl

theorem compare_half_reject (s : Cpu) (live : s.ms = none) :
    (execute compareSBound s).flags.cf = true ↔ (halfOrderWordsAt s).value < (words s).value := by
  rw [(compare_half_effect s live).borrow, borrow_limbs]

def branchCarry (want : Bool) (rel : Val) : Instr :=
  ⟨.jcc (if want then .b else .ae) rel, 6⟩

theorem compare_r_site :
    checkPath 0x68 (Crypto.P256.PointLoad.X86_64.compareModulus ++ [branchCarry false 0x3ca#64]) =
      true := by decide +kernel

theorem compare_s_site :
    checkPath 0xde (compareSBound ++ [branchCarry true 0x354#64]) = true := by decide +kernel

theorem compare_r_accept (s : Cpu) (live : s.ms = none) :
    (execute Crypto.P256.PointLoad.X86_64.compareModulus s).flags.cf = true ↔
      (words s).value < (Crypto.P256.PointLoad.X86_64.modulusWordsAt s).value :=
  Crypto.P256.PointLoad.X86_64.compare_accept s live

theorem branch_carry_effect (s : Cpu) (want : Bool) (rel : Val) (live : s.ms = none)
    (target : canonical (s.rip + 6#64 + rel) = true) :
    step (branchCarry want rel) s =
      {s with rip := s.rip + 6#64 + (if s.flags.cf == want then rel else 0#64)} := by
  cases want <;> unfold branchCarry <;> rw [step_jcc _ _ live (fun _ => target)] <;>
    cases flag : s.flags.cf <;> simp [Cc.eval, flag]

end Discv5.Imported.Secp256k1Verify.X86_64
