import Proofs.Discv5PacketEncodeX86_64Epilogue
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (spillAddress spillRegister spills continuation)
open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged read_write_word)

variable {targets : Children} {calls : CallWords}

theorem slot_nat {s : Cpu} (entry : SaveEntry targets calls s) {n : Nat} (bound : n ≤ 7) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have enough := entry.stackLower
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]

theorem slots_separate {s : Cpu} (entry : SaveEntry targets calls s) {i k : Nat}
    (one : 0 < i) (two : 0 < k) (first : i ≤ 7) (second : k ≤ 7) (distinct : i ≠ k) :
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

private theorem read_other_slot {s : Cpu} (entry : SaveEntry targets calls s) (memory : Mem)
    (value : Val) {i k : Nat} (one : 0 < i) (two : 0 < k)
    (first : i ≤ 7) (second : k ≤ 7) (distinct : i ≠ k) :
    (memory.writeSize .q (spillAddress s k) value).readSize .q (spillAddress s i) =
      memory.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  exact writeN_outside memory _ _ value 8 (slots_separate entry one two first second distinct j hj)

theorem saved_word {s : Cpu} (entry : SaveEntry targets calls s) (n : Nat) (room : n ≤ 6)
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


theorem saved_after {s : Cpu} {m : Mem} (entry : SaveEntry targets calls s)
    (same : ∀ i < 6, ∀ j < 8, m.read (spillAddress s (i+1) + BitVec.ofNat 64 j) =
      (frameState s).mem.read (spillAddress s (i+1) + BitVec.ofNat 64 j))
    (link : ∀ j < 8, m.read (s.regs.rsp + BitVec.ofNat 64 j) =
      (frameState s).mem.read (s.regs.rsp + BitVec.ofNat 64 j))
    (fits : s.regs.rsp.toNat + 8 ≤ 2^64) :
    (∀ i < 6, m.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i)) ∧
    m.readSize .q s.regs.rsp = continuation s := by
  constructor
  · intro i hi
    exact (read_word_unchanged _ (same i hi)).trans
      (saved_word entry 6 (by decide) hi)
  apply read_word_unchanged
  intro j hj
  apply (link j hj).trans
  apply spills_outside entry 6 (by decide)
  have low := entry.stackLower
  have sub : (stack s).base.toNat = s.regs.rsp.toNat - 2424 := BitVec.toNat_sub_of_le low
  intro hit
  have upper : (s.regs.rsp + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 2424 := hit.2
  rw [sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at upper
  omega

end Discv5.PacketEncode.X86_64
