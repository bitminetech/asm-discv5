import Proofs.Discv5BucketX86_64Invoke

set_option maxRecDepth 4000

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

theorem slot_nat {a : Authority} {s : Cpu} (entry : Entry a s) {n : Nat} (bound : n ≤ 8) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have enough := entry.stackLower
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]

theorem slots_separate {a : Authority} {s : Cpu} (entry : Entry a s) {i k : Nat}
    (one : 0 < i) (two : 0 < k) (first : i ≤ 8) (second : k ≤ 8) (distinct : i ≠ k) :
    ∀ j < 8, ∀ q < 8,
      spillAddress s i + BitVec.ofNat 64 j ≠ spillAddress s k + BitVec.ofNat 64 q := by
  intro j hj q hq equal
  have h := congrArg BitVec.toNat equal
  have natI := slot_nat entry first
  have natK := slot_nat entry second
  have stackFits := s.regs.rsp.isLt
  have stackLower := entry.stackLower
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    natI, natK, Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * i + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * k + q < 2^64 by omega)] at h
  omega

private theorem read_other_slot {a : Authority} {s : Cpu} (entry : Entry a s) (memory : Mem)
    (value : Val) {i k : Nat} (one : 0 < i) (two : 0 < k)
    (first : i ≤ 8) (second : k ≤ 8) (distinct : i ≠ k) :
    (memory.writeSize .q (spillAddress s k) value).readSize .q (spillAddress s i) =
      memory.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  exact writeN_outside memory _ _ value 8 (slots_separate entry one two first second distinct j hj)

theorem saved_word {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (room : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · rw [read_other_slot entry _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

theorem returned_saved_word {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (used : i < 6) :
    (callMemory s).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  unfold callMemory
  rw [read_other_slot entry _ _ (by omega) (by decide) (by omega) (by decide) (by omega)]
  exact saved_word entry 6 (by decide) used

theorem caller_return_slot {a : Authority} {s : Cpu} (entry : Entry a s) :
    (callMemory s).readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i within
  apply call_memory_outside entry
  intro stackHit
  exact (entry.stackSeparate _ stackHit).2.2.2.2 (offset_in entry.returnSlotValid within)

end Discv5.Bucket.X86_64
