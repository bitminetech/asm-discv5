import Proofs.Discv5CandidateInsertX86_64CountPrepare

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

theorem storeCount {a : Authority} {initial s : Cpu} {n : Val}
    (entry : Entry a initial) (ready : CountReady initial s n) :
    let t := writeWord s (countAddress initial) (clampedWord n) (sitePC initial.rip 62)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip 61 (countAddress initial)] t ∧
      MutableCursor initial 62 t := by
  have inside : ∀ j < 8, (tableLoan initial).Contains (s.regs.get .rbx + 48#64 + BitVec.ofNat 64 j) := by
    intro j hj
    simpa [Regs.get, ready.lookupReg, countAddress] using count_word_table entry j hj
  have result := ready.cursor.storeAt (j := 62) entry .rbx .rax 48 4 rfl (by decide) inside
  simpa [Regs.get, ready.lookupReg, ready.value, countAddress] using result

theorem clampedWord_value (v : Val) (bound : v.toNat ≤ 16) :
    clampedWord v = BitVec.ofNat 64 (min (v.toNat + 1) 16) := by
  have small : v.toNat + 1 < 2^64 := by omega
  have next : (v + 1#64).toNat = v.toNat + 1 := by
    rw [BitVec.toNat_add]
    simp [Nat.mod_eq_of_lt small]
  by_cases less : v.toNat + 1 ≤ 16
  · have gt : (v + 1#64).ult 16#64 = decide (v.toNat + 1 < 16) := by
      simp [BitVec.ult, next]
    have eq : ((v + 1#64) == 16#64) = decide (v.toNat + 1 = 16) := by
      apply Bool.eq_iff_iff.mpr
      simp [← BitVec.toNat_inj, next]
    rw [clampedWord, gt, eq, Nat.min_eq_left less]
    have no : (!decide (v.toNat + 1 < 16) && !decide (v.toNat + 1 = 16)) = false := by
      apply Bool.eq_false_iff.mpr
      simp
      omega
    rw [no]
    simp only [Bool.false_eq_true, if_false]
    apply BitVec.eq_of_toNat_eq
    simp [next, Nat.mod_eq_of_lt small]
  · have greater : 16 < v.toNat + 1 := by omega
    have gt : (v + 1#64).ult 16#64 = false := by simp [BitVec.ult, next, Nat.not_lt.mpr (by omega : 16 ≤ v.toNat + 1)]
    have neq : ((v + 1#64) == 16#64) = false := by
      apply Bool.eq_false_iff.mpr
      simp [← BitVec.toNat_inj, next, show v.toNat + 1 ≠ 16 by omega]
    simp [clampedWord, gt, neq, Nat.min_eq_right (by omega : 16 ≤ v.toNat + 1)]

end Discv5.CandidateInsert.X86_64
