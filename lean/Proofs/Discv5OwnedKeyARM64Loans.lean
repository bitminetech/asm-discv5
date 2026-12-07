import Proofs.Discv5OwnedKeyARM64Step
import Proofs.Discv5OwnedKeyReference

namespace Discv5.OwnedKey.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in saved_length read32_agrees)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

def rowAddress (s : State) (i : Nat) : Address :=
  (metadata s).base + BitVec.ofNat 64 (2 * i)

def nameAddress (s : State) (i : Candidate) : Address :=
  (names s).base + BitVec.ofNat 64 (start i)

theorem metadata_base (s : State) : (metadata s).base = s.pc + 128#64 := rfl

theorem names_base (s : State) : (names s).base = s.pc - 15760#64 := by
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem metadata_valid {s : State} (entry : Entry s) : (metadata s).Valid := by
  change (metadata s).base.toNat + 12 ≤ 2^64
  rw [metadata_base, BitVec.toNat_add]
  change (s.pc.toNat + 128) % 2^64 + 12 ≤ 2^64
  have fit := entry.metadataValid
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem names_valid {s : State} (entry : Entry s) : (names s).Valid := by
  change (names s).base.toNat + 33 ≤ 2^64
  rw [names_base, BitVec.toNat_sub_of_le (by have lo := entry.calleeBelow; change 15760 ≤ s.pc.toNat; omega)]
  change s.pc.toNat - 15760 + 33 ≤ 2^64
  have hi := s.pc.isLt
  omega

theorem callee_nat {s : State} (entry : Entry s) :
    (target s.pc).toNat = s.pc.toNat - 0x4600 := BitVec.toNat_sub_of_le entry.calleeBelow

theorem callee_valid {s : State} (entry : Entry s) : (calleeCode s).Valid := by
  change (target s.pc).toNat + 44 ≤ 2^64
  rw [callee_nat entry]
  have lo := entry.calleeBelow
  have hi := s.pc.isLt
  omega

private theorem loan_byte {s : State} (entry : Entry s) {r : Region} (valid : r.Valid)
    (separate : r.Disjoint (stack s)) (i : Nat) (inside : i < r.size) :
    (spilled s).read8 (r.base + BitVec.ofNat 64 i) = s.mem.read8 (r.base + BitVec.ofNat 64 i) := by
  unfold spilled Memory.read8
  rw [stack_prefix_outside entry (by rw [saved_length]; decide)
    (separate _ (offset_in valid inside))]

theorem spill_byte_permission {s : State} (a : Address) (grant : s.mem.canRead a 1 = true) :
    (spilled s).canRead a 1 = true :=
  Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ grant

theorem metadata_byte {s : State} (entry : Entry s) (i : Candidate) (offset : Nat) (fits : offset < 2) :
    let a := rowAddress s i.val + BitVec.ofNat 64 offset
    (spilled s).canRead a 1 = true ∧
      (spilled s).read8 a = Image.metadata[2 * i.val + offset]!.toBitVec := by
  change (spilled s).canRead ((metadata s).base + BitVec.ofNat 64 (2 * i.val) + BitVec.ofNat 64 offset) 1 = true ∧ _
  have addr : rowAddress s i.val + BitVec.ofNat 64 offset =
      (metadata s).base + BitVec.ofNat 64 (2 * i.val + offset) := by
    unfold rowAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change (spilled s).canRead (rowAddress s i.val + BitVec.ofNat 64 offset) 1 = true ∧
    (spilled s).read8 (rowAddress s i.val + BitVec.ofNat 64 offset) = _
  rw [addr]
  have inside : 2 * i.val + offset < (metadata s).size := by
    change 2 * i.val + offset < 12
    have bound := i.isLt
    omega
  exact ⟨spill_byte_permission _ (entry.metadataRead _ inside),
    (loan_byte entry (metadata_valid entry) (entry.separateStack _ (by simp)) _ inside).trans
      (entry.metadataImage _ inside)⟩

theorem names_byte {s : State} (entry : Entry s) (i : Candidate) (k : Nat) (fits : k < count i) :
    let a := nameAddress s i + BitVec.ofNat 64 k
    (spilled s).canRead a 1 = true ∧ (spilled s).read8 a = (tableKey i)[k]! := by
  change (spilled s).canRead ((names s).base + BitVec.ofNat 64 (start i) + BitVec.ofNat 64 k) 1 = true ∧
    (spilled s).read8 ((names s).base + BitVec.ofNat 64 (start i) + BitVec.ofNat 64 k) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, table_byte i k fits]
  have inside : start i + k < (names s).size := by
    change start i + k < Image.names.length
    have bound := table_bounds i
    omega
  exact ⟨spill_byte_permission _ (entry.namesRead _ inside),
    (loan_byte entry (names_valid entry) (entry.separateStack _ (by simp)) _ inside).trans
      (entry.namesImage _ inside)⟩

theorem input_size {s : State} {i : Candidate} (length : keyLength s = BitVec.ofNat 64 (count i)) :
    (input s).size = count i := by
  have present : ∀ j : Candidate, [2#64, 3, 4, 9].contains (BitVec.ofNat 64 (count j)) = true := by decide +kernel
  have numeric : ∀ j : Candidate, (BitVec.ofNat 64 (count j)).toNat = count j := by decide +kernel
  have yes : compared s = true := by unfold compared; rw [length, present i]
  simp only [input, yes, if_true, length, numeric i]

theorem key_byte {s : State} (entry : Entry s) {i : Candidate}
    (length : keyLength s = BitVec.ofNat 64 (count i)) (k : Nat) (fits : k < count i) :
    let a := key s + BitVec.ofNat 64 k
    (spilled s).canRead a 1 = true ∧ (spilled s).read8 a = keyByte s k := by
  have inside : k < (input s).size := input_size length ▸ fits
  exact ⟨spill_byte_permission _ (entry.inputRead k inside),
    loan_byte entry entry.inputValid (entry.separateStack _ (by simp)) k inside⟩

theorem callee_image_after_spill {s : State} (entry : Entry s) :
    Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) (spilled s) := by
  intro i inside
  obtain ⟨align, grant, word⟩ := entry.calleeImage i inside
  refine ⟨align, ?_, ?_⟩
  · unfold spilled Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) word
    intro k hk
    apply stack_prefix_outside entry (by rw [saved_length]; decide)
    apply entry.separateStack (calleeCode s) (by simp)
    have fit : 4 * i + k < (calleeCode s).size := by
      change 4 * i + k < 44
      change i < 11 at inside
      omega
    have incl := offset_in (callee_valid entry) fit
    change (calleeCode s).Contains (target s.pc + BitVec.ofNat 64 (4 * i + k)) at incl
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at incl

theorem name_extent {s : State} (entry : Entry s) (i : Candidate) :
    (Region.mk (nameAddress s i) (count i)).Valid := by
  have total := names_valid entry
  have span := table_bounds i
  have size : (names s).size = Image.names.length := rfl
  have cap : (names s).base.toNat + Image.names.length ≤ 2^64 := by
    change (names s).base.toNat + (names s).size ≤ 2^64 at total
    rwa [size] at total
  have small : start i < 2^64 := by
    change start i + count i ≤ 33 at span
    omega
  change (nameAddress s i).toNat + count i ≤ 2^64
  unfold nameAddress
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have modBound := Nat.mod_le ((names s).base.toNat + start i) (2^64)
  omega

theorem count_word (i : Candidate) :
    Image.metadata[2 * i.val + 1]!.toBitVec.zeroExtend 64 = BitVec.ofNat 64 (count i) :=
  (by decide +kernel : ∀ k : Candidate,
    Image.metadata[2 * k.val + 1]!.toBitVec.zeroExtend 64 = BitVec.ofNat 64 (count k)) i

theorem start_word (i : Candidate) :
    Image.metadata[2 * i.val]!.toBitVec.zeroExtend 64 = BitVec.ofNat 64 (start i) :=
  (by decide +kernel : ∀ k : Candidate,
    Image.metadata[2 * k.val]!.toBitVec.zeroExtend 64 = BitVec.ofNat 64 (start k)) i

theorem count_nat (i : Candidate) : (BitVec.ofNat 64 (count i)).toNat = count i :=
  (by decide +kernel : ∀ k : Candidate, (BitVec.ofNat 64 (count k)).toNat = count k) i

end Discv5.OwnedKey.ARM64
