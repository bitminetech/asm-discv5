import Proofs.Discv5OwnedKeyX86_64Step
import Proofs.Discv5OwnedKeyReference

namespace Discv5.OwnedKey.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged spillAddress)

def rowAddress (s : Cpu) (i : Nat) : Address :=
  (metadata s).base + BitVec.ofNat 64 (2 * i)

def nameAddress (s : Cpu) (i : Candidate) : Address :=
  (names s).base + BitVec.ofNat 64 (start i)

theorem metadata_valid {auth : Authority} {s : Cpu} (entry : Entry auth s) : (metadata s).Valid := by
  change (s.rip + 101#64).toNat + 12 ≤ 2^64
  rw [BitVec.toNat_add]
  change (s.rip.toNat + 101) % 2^64 + 12 ≤ 2^64
  have fits := entry.metadataValid
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem names_valid {auth : Authority} {s : Cpu} (entry : Entry auth s) : (names s).Valid := by
  change (s.rip + (-14656#64)).toNat + 33 ≤ 2^64
  rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le (by have lo := entry.calleeBelow; change 14656 ≤ s.rip.toNat; omega)]
  change s.rip.toNat - 14656 + 33 ≤ 2^64
  have high := s.rip.isLt
  omega

theorem Frame.lengthByte {auth : Authority} {s : Cpu} (entry : Entry auth s)
    {m : Mem} (frame : Frame s m) (i : Candidate) (k : Nat) (off : k < 2) :
    m.read (rowAddress s i.val + BitVec.ofNat 64 k) = Image.metadata[2 * i.val + k]!.toBitVec := by
  unfold rowAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have bound : 2 * i.val + k < (metadata s).size := by
    change 2 * i.val + k < 12
    have h := i.isLt
    omega
  have outside : ¬(stack s).Contains ((metadata s).base + BitVec.ofNat 64 (2 * i.val + k)) := by
    intro stackHit
    exact (entry.stackSeparate _ stackHit).2.2.1 (offset_in (metadata_valid entry) bound)
  rw [frame _ outside]
  exact entry.metadataImage _ bound

theorem Frame.nameByte {auth : Authority} {s : Cpu} (entry : Entry auth s)
    {m : Mem} (frame : Frame s m) (i : Candidate) (k : Nat) (hi : k < count i) :
    m.read (nameAddress s i + BitVec.ofNat 64 k) = (tableKey i)[k]! := by
  unfold nameAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, table_byte i k hi]
  have bound : start i + k < (names s).size := by
    change start i + k < Image.names.length
    have h := table_bounds i
    omega
  have outside : ¬(stack s).Contains ((names s).base + BitVec.ofNat 64 (start i + k)) := by
    intro stackHit
    exact (entry.stackSeparate _ stackHit).2.2.2.1 (offset_in (names_valid entry) bound)
  rw [frame _ outside]
  exact entry.namesImage _ bound

theorem Frame.continuation {auth : Authority} {s : Cpu} (entry : Entry auth s)
    {m : Mem} (frame : Frame s m) : m.readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i hi
  apply frame
  intro stackHit
  exact (entry.stackSeparate _ stackHit).2.2.2.2.2 (offset_in entry.returnSlotValid hi)

theorem input_size {s : Cpu} {i : Candidate} (length : keyLength s = BitVec.ofNat 64 (count i)) :
    (input s).size = count i := by
  have present : ∀ j : Candidate, [2#64, 3, 4, 9].contains (BitVec.ofNat 64 (count j)) = true := by decide +kernel
  have numeric : ∀ j : Candidate, (BitVec.ofNat 64 (count j)).toNat = count j := by decide +kernel
  have yes : compared s = true := by unfold compared; rw [length, present i]
  simp only [input, yes, if_true, length, numeric i]

theorem name_extent {auth : Authority} {s : Cpu} (entry : Entry auth s) (i : Candidate) :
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

theorem Frame.keyByte {auth : Authority} {s : Cpu} (entry : Entry auth s)
    {m : Mem} (frame : Frame s m) (i : Candidate)
    (same : keyLength s = BitVec.ofNat 64 (count i)) (k : Nat) (hi : k < count i) :
    m.read (key s + BitVec.ofNat 64 k) = X86_64.keyByte s k := by
  apply frame
  intro stackHit
  have valid : k < (input s).size := input_size same ▸ hi
  exact (entry.stackSeparate _ stackHit).2.2.2.2.1 (offset_in entry.inputValid valid)

theorem call_slot_valid {a : Authority} {s : Cpu} (entry : Entry a s) :
    (Region.mk (spillAddress s 8) 8).Valid := by
  change (spillAddress s 8).toNat + 8 ≤ 2^64
  rw [slot_nat entry (by decide)]
  have enough := entry.stackLower
  have top := s.regs.rsp.isLt
  omega

theorem call_slot_aligned {a : Authority} {s : Cpu} (entry : Entry a s) :
    (spillAddress s 8).toNat % 16 = 8 := by
  rw [slot_nat entry (by decide)]
  have enough := entry.stackLower
  have aligned := entry.stackAligned
  omega

end Discv5.OwnedKey.X86_64
