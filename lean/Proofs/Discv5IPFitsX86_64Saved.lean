import Proofs.Discv5IPFitsX86_64Step

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister spillAddress spills read_word_unchanged read_write_word writeN_outside
  offset_in)

set_option maxRecDepth 4000

private theorem saved_address {g : Grants} {s : Cpu} (entry : Entry g s) {i k : Nat}
    (positive : 0 < i) (listed : i ≤ 6) (inside : k < 8) :
    (spillAddress s i + BitVec.ofNat 64 k).toNat = s.regs.rsp.toNat - 8 * i + k := by
  have lower := entry.stackLower
  have upper := s.regs.rsp.isLt
  have offset : (BitVec.ofNat 64 (8 * i)).toNat = 8 * i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have base : (spillAddress s i).toNat = s.regs.rsp.toNat - 8 * i := by
    unfold spillAddress
    rw [BitVec.toNat_sub_of_le (by
      change (BitVec.ofNat 64 (8 * i)).toNat ≤ s.regs.rsp.toNat
      rw [offset]
      omega), offset]
  rw [BitVec.toNat_add, base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega)]

private theorem saved_separate {g : Grants} {s : Cpu} (entry : Entry g s)
    {i j k l : Nat} (iPos : 0 < i) (jPos : 0 < j) (iFit : i ≤ 6) (jFit : j ≤ 6)
    (other : i ≠ j) (byteA : k < 8) (byteB : l < 8) :
    spillAddress s i + BitVec.ofNat 64 k ≠ spillAddress s j + BitVec.ofNat 64 l := by
  intro eq
  have addr := congrArg BitVec.toNat eq
  rw [saved_address entry iPos iFit byteA, saved_address entry jPos jFit byteB] at addr
  have lower := entry.stackLower
  omega

private theorem original_saved {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fits : n ≤ 6)
    {i : Nat} (saved : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases last : i = n
    · subst i
      exact read_write_word _ _ _
    · have unchanged :
          ((spills s n).writeSize .q (spillAddress s (n + 1)) (s.regs.get (spillRegister n))).readSize
              .q (spillAddress s (i + 1)) =
            (spills s n).readSize .q (spillAddress s (i + 1)) := by
        apply read_word_unchanged
        intro k hk
        exact writeN_outside _ _ _ _ 8 (fun l hl => saved_separate entry (by omega) (by omega)
          (by omega) (by omega) (by omega) hk hl)
      rw [unchanged]
      exact ih (by omega) (by omega)

theorem restored_word {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : stableSaves s t)
    {i : Nat} (saved : i < 6) :
    t.mem.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  rw [← original_saved entry 6 (by decide) saved]
  apply read_word_unchanged
  intro k hk
  apply stable
  intro overlap
  have addr := saved_address entry (show 0 < i + 1 by omega) (show i + 1 ≤ 6 by omega) hk
  have bound := overlap.2
  change (spillAddress s (i + 1) + BitVec.ofNat 64 k).toNat < (s.regs.rsp - 96#64).toNat + 48 at bound
  rw [addr, BitVec.toNat_sub_of_le entry.stackLower] at bound
  change s.regs.rsp.toNat - 8 * (i + 1) + k < s.regs.rsp.toNat - 96 + 48 at bound
  have lower := entry.stackLower
  omega

theorem caller_return_word {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : stableBytes s t) :
    t.mem.readSize .q s.regs.rsp = returnPC s := by
  apply read_word_unchanged
  intro i hi
  apply stable
  exact entry.distinctStack _ (by simp [inputLoans, codeLoans]) _
    (offset_in entry.returnSlotValid hi)

end Discv5.IPFits.X86_64
