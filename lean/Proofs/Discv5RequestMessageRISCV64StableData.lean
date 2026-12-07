import Proofs.Discv5RequestMessageRISCV64Geometry

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
private theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

private theorem mapped_octet (m : LinuxMapping) (p : Address) (width byte : Nat) (within : byte < width) :
    (mappedBytes m p width).extractLsb' (8 * byte) 8 = m.byteAt (p + BitVec.ofNat 64 byte) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', mapped_word_bit m p width byte i within hi]
  simp [hi]


theorem mapped_read_equal (before after : LinuxMapping) (address : Address) (width : Nat)
    (same : ∀ i < width, after.byteAt (address + BitVec.ofNat 64 i) = before.byteAt (address + BitVec.ofNat 64 i)) :
    mappedBytes after address width = mappedBytes before address width := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit valid
  have octet : bit / 8 < width := by omega
  have offset : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have split : 8 * (bit / 8) + bit % 8 = bit := by omega
  have stable := same _ octet
  have left := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet after address width (bit / 8) octet)
  have right := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet before address width (bit / 8) octet)
  dsimp only at left right
  rw [BitVec.getLsbD_extractLsb'] at left right
  simp only [offset, decide_true, Bool.true_and, split] at left right
  exact left.trans ((congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8)) stable).trans right.symm)

theorem read_stable {p : Placement} {s t : Machine} {base address : Address}
    (entry : Entry p s base) (frame : Frame p s t) (width : Nat)
    (readable : ∃ r ∈ inputs p s, Span r address width) :
    mappedBytes (view p t) address width = mappedBytes (view p s) address width := by
  obtain ⟨region, input, addresses⟩ := readable
  apply mapped_read_equal
  intro i fit
  exact stable_unchanged entry frame ⟨region, List.mem_append_right _ input, addresses i fit⟩

end Discv5.RequestMessage.RISCV64
