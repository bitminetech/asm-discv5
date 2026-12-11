import ImportedProofs.Discv5MessageDecrypt.ARM64.Stages
import ImportedProofs.Discv5MessageDecrypt.ARM64.Copy
import ImportedProofs.Discv5MessageDecrypt.Reference
import Proofs.Discv5BucketARM64Memory

namespace Discv5.MessageDecrypt.ARM64

open Arm64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)
open Discv5.Copy.ARM64 (Within readBytes readBytes_length)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

private theorem nth_readBytes (mem : Memory) (p : BitVec 64) (n i : Nat) (fit : i < n) :
    (readBytes mem p n)[i]'(by rw [readBytes_length]; exact fit) = mem.read8 (p + BitVec.ofNat 64 i) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      change (mem.read8 p :: readBytes mem (p + 1#64) n)[i + 1]'_ = _
      rw [List.getElem_cons_succ, ih (p + 1#64) i (by omega)]
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
      congr 1
      ac_rfl

private theorem offsets_disjoint (base : BitVec 64) (a b : Nat)
    (apart : a + 8 ≤ b ∨ b + 8 ≤ a) (smallA : a + 8 ≤ 106) (smallB : b + 8 ≤ 106) :
    ∀ i < 8, ¬Within (base + BitVec.ofNat 64 b) 8 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 i) := by
  intro i ih same
  obtain ⟨j, jh, eq⟩ := same
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at eq
  have index : BitVec.ofNat 64 (a + i) = BitVec.ofNat 64 (b + j) := by bv_omega
  have value := congrArg BitVec.toNat index
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a + i < 2^64),
    Nat.mod_eq_of_lt (by omega : b + j < 2^64)] at value
  omega

theorem copy_descriptor_fields (s : State) :
    (copyDescriptor s).read64 s.sp = 1304#64 ∧
    (copyDescriptor s).read64 (s.sp + 8#64) = 24#64 ∧
    (copyDescriptor s).read64 (s.sp + 16#64) = s.readReg64 .x24 := by
  let count := s.mem.write64 (s.sp + 16#64) (s.readReg64 .x24)
  let capacity := count.write64 s.sp 1304#64
  have off0 (i : Nat) (fit : i < 8) :
      ¬Within (s.sp + 8#64) 8 (s.sp + BitVec.ofNat 64 i) := by
    simpa using offsets_disjoint s.sp 0 8 (by decide) (by decide) (by decide) i fit
  have off16 := offsets_disjoint s.sp 16 8 (by decide) (by decide) (by decide)
  have cap16 (i : Nat) (fit : i < 8) :
      ¬Within s.sp 8 (s.sp + 16#64 + BitVec.ofNat 64 i) := by
    simpa using offsets_disjoint s.sp 16 0 (by decide) (by decide) (by decide) i fit
  refine ⟨?_, read64_write64 capacity _ _, ?_⟩
  · exact (read64_write64_disjoint capacity _ _ _ off0).trans (read64_write64 count _ _)
  · exact (read64_write64_disjoint capacity _ _ _ off16).trans
      ((read64_write64_disjoint count _ _ _ cap16).trans (read64_write64 s.mem _ _))

theorem copy_descriptor_keeps (s : State) (p : BitVec 64) (away : ¬Within s.sp 24 p) :
    (copyDescriptor s).cells p = s.mem.cells p := by
  have distinct (offset : Nat) (fit : offset + 8 ≤ 24) :
      ¬Within (s.sp + BitVec.ofNat 64 offset) 8 p := by
    rintro ⟨i, bound, byte⟩
    apply away
    exact ⟨offset + i, by omega, by rw [byte, BitVec.ofNat_add, BitVec.add_assoc]⟩
  exact (write64_outside _ _ _ _ (distinct 8 (by decide))).trans
    ((write64_outside _ _ _ _ (by simpa using distinct 0 (by decide))).trans
      (write64_outside _ _ _ _ (distinct 16 (by decide))))

private theorem fields_outside_copy (base : BitVec 64) (n : Nat) (fits : n ≤ 1280)
    (a : Nat) (header : a < 24) :
    ¬Within (base + 24#64) n (base + BitVec.ofNat 64 a) := by
  rintro ⟨i, inside, atByte⟩
  have small : i + 24 < 2^64 := by omega
  rw [BitVec.add_assoc] at atByte
  have index : BitVec.ofNat 64 a = BitVec.ofNat 64 (24 + i) := by
    rw [BitVec.ofNat_add]
    bv_omega
  have value := congrArg BitVec.toNat index
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2^64),
    Nat.mod_eq_of_lt (by omega : 24 + i < 2^64)] at value
  omega

/-- The actual Copy destination is the payload of the wrapper's freshly
constructed sealed ByteList. The verified Copy frame preserves its three words. -/
theorem sealed_input_encoded {guard input out : State} {packet : ByteArray} {header : Header}
    (matched : MatchingDecode packet header)
    (stack : Discv5.Copy.ARM64.destination input = guard.sp + 24#64)
    (count : Discv5.Copy.ARM64.size input = (sealed packet header).size)
    (stored : guard.readReg64 .x24 = BitVec.ofNat 64 (sealed packet header).size)
    (memory : input.mem = copyDescriptor guard)
    (copied : readBytes out.mem (Discv5.Copy.ARM64.destination input) (Discv5.Copy.ARM64.size input) =
      Discv5.Copy.reference (readBytes input.mem
        (Discv5.Copy.ARM64.source input) (Discv5.Copy.ARM64.size input)))
    (sourceByte : ∀ i : Fin (sealed packet header).size,
      input.mem.read8 (Discv5.Copy.ARM64.source input + BitVec.ofNat 64 i.val) =
        (sealed packet header)[i.val]!.toBitVec)
    (frame : ∀ p, ¬Within (Discv5.Copy.ARM64.destination input) (Discv5.Copy.ARM64.size input) p →
      out.mem.cells p = input.mem.cells p) :
    EncodedByteList out.mem guard.sp (sealedList packet header) := by
  obtain ⟨_, _, decoded⟩ := matched
  have span : (sealed packet header).size ≤ 1280 := Nat.le_trans decoded.sealed_size.2 (by decide)
  have word (off : Nat) (fit : off + 8 ≤ 24) :
      out.mem.read64 (guard.sp + BitVec.ofNat 64 off) =
        (copyDescriptor guard).read64 (guard.sp + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [← memory, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply frame
    rw [stack, count]
    exact fields_outside_copy guard.sp _ span _ (by have := j.isLt; omega)
  have first := word 0 (by decide)
  simp only [BitVec.add_zero] at first
  have fields := copy_descriptor_fields guard
  refine ⟨first.trans fields.1, (word 8 (by decide)).trans fields.2.1,
    (word 16 (by decide)).trans (fields.2.2.trans stored), ?_⟩
  intro i
  have fit : i.val < Discv5.Copy.ARM64.size input := count.symm ▸ i.isLt
  rw [Discv5.Copy.reference] at copied
  have byte := congrArg (fun data : List (BitVec 8) => data[i.val]!) copied
  change (readBytes out.mem (Discv5.Copy.ARM64.destination input) (Discv5.Copy.ARM64.size input))[i.val]! =
    (readBytes input.mem (Discv5.Copy.ARM64.source input) (Discv5.Copy.ARM64.size input))[i.val]! at byte
  rw [getElem!_pos _ _ (by rw [readBytes_length]; exact fit),
    getElem!_pos _ _ (by rw [readBytes_length]; exact fit),
    nth_readBytes _ _ _ _ fit, nth_readBytes _ _ _ _ fit, stack,
    BitVec.add_assoc, ← BitVec.ofNat_add] at byte
  exact byte.trans (sourceByte i)

end Discv5.MessageDecrypt.ARM64
