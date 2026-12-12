import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentArguments
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentCopy

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (write64_cells_outside read8_of_cell region_store_delta)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Reference (ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem word_from_bytes {a b : Memory} (p : Addr)
    (same : ∀ j : Nat, j < 8 → a.read8 (p + BitVec.ofNat 64 j) = b.read8 (p + BitVec.ofNat 64 j)) :
    a.read64 p = b.read64 p := by
  unfold Arm64.Memory.read64
  rw [same 7 (by decide), same 6 (by decide), same 5 (by decide), same 4 (by decide),
    same 3 (by decide), same 2 (by decide), same 1 (by decide), same 0 (by decide)]

theorem prepared_header_frame (s : CPU) (p : Addr)
    (outside : 24 ≤ (p - (s.reg 2#5 + 112#64)).toNat) :
    (sealedHeaderMemory s).cells p = s.mem.cells p := by
  let base := s.reg 2#5 + 112#64
  have after8 : 8 ≤ (p - (base + 8#64)).toNat := region_store_delta base p 8 24 8 (by decide) outside
  have after0 : 8 ≤ (p - base).toNat := Nat.le_trans (by decide) outside
  have after16 : 8 ≤ (p - (base + 16#64)).toNat := region_store_delta base p 16 24 8 (by decide) outside
  exact (write64_cells_outside _ _ _ _ after8).trans
    ((write64_cells_outside _ _ _ _ after0).trans (write64_cells_outside _ _ _ _ after16))

private theorem word_avoids_write (m : Memory) (base : Addr) (a b : Nat) (v : Addr)
    (apart : a + 8 ≤ b ∨ b + 8 ≤ a) (aSmall : a + 8 ≤ 24) (bSmall : b + 8 ≤ 24) :
    (m.write64 (base + BitVec.ofNat 64 b) v).read64 (base + BitVec.ofNat 64 a) =
    m.read64 (base + BitVec.ofNat 64 a) := by
  apply word_from_bytes
  intro j fit
  apply read8_of_cell
  apply write64_cells_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have addr : (base + BitVec.ofNat 64 (a + j) - (base + BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a + j) - BitVec.ofNat 64 b := by bv_omega
  rw [addr]
  by_cases order : b ≤ a + j
  · rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2^64 by omega),
        Nat.mod_eq_of_lt (show a + j < 2^64 by omega)]
      omega
    · change (BitVec.ofNat 64 b).toNat ≤ (BitVec.ofNat 64 (a + j)).toNat
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2^64 by omega),
        Nat.mod_eq_of_lt (show a + j < 2^64 by omega)]
      exact order
  · rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2^64 by omega),
      Nat.mod_eq_of_lt (show a + j < 2^64 by omega)]
    omega

private theorem read_fresh_word (m : Memory) (address value : Addr) :
    (m.write64 address value).read64 address = value := by
  simpa [Crypto.HMACSHA256.ARM64.writeWords] using
    Crypto.HMACSHA256.ARM64.writeWords_word m address (fun _ => value) 1 0 (by decide) (by decide)

theorem prepared_header_words (s : CPU) :
    let base := s.reg 2#5 + 112#64
    (sealedHeaderMemory s).read64 base = 1304#64 ∧
    (sealedHeaderMemory s).read64 (base + 8#64) = 24#64 ∧
    (sealedHeaderMemory s).read64 (base + 16#64) = s.reg 22#5 := by
  let base := s.reg 2#5 + 112#64
  let t := s.mem.write64 (base + 16#64) (s.reg 22#5)
  let u := t.write64 base 1304#64
  change (u.write64 (base+8#64) 24#64).read64 base = _ ∧
    (u.write64 (base+8#64) 24#64).read64 (base+8#64) = _ ∧
    (u.write64 (base+8#64) 24#64).read64 (base+16#64) = _
  have w0 := word_avoids_write u base 0 8 24#64 (by decide) (by decide) (by decide)
  have w16 := word_avoids_write u base 16 8 24#64 (by decide) (by decide) (by decide)
  have u16 := word_avoids_write t base 16 0 1304#64 (by decide) (by decide) (by decide)
  simp only [BitVec.add_zero] at w0 u16
  refine ⟨w0.trans (read_fresh_word _ _ _), read_fresh_word _ _ _,
    w16.trans (u16.trans (read_fresh_word _ _ _))⟩

theorem copied_sealed_header {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {guard inp out : CPU} {start final : RegisterMachine} {packet : ByteList} {header : Header}
    (matched : MatchingDecode packet.bytes header)
    (args : inp.reg 10 = guard.reg 2#5 + 112#64 + 24#64)
    (n : (inp.reg 12).toNat = (sealed packet.bytes header).size)
    (count : (guard.reg 22#5).toNat = (sealed packet.bytes header).size)
    (memory : inp.mem = sealedHeaderMemory guard)
    (copy : CopyResult linked layout ordinary inp out start final)
    (source : ∀ i : Fin (sealed packet.bytes header).size,
      inp.mem.read8 (inp.reg 11 + BitVec.ofNat 64 i.val) = (sealed packet.bytes header)[i.val]!.toBitVec) :
    EncodedByteList out.mem (guard.reg 2#5 + 112#64) (sealedList packet.bytes header) := by
  obtain ⟨_, _, decoded⟩ := matched
  let base := guard.reg 2#5 + 112#64
  have span := decoded.sealed_size.2
  have preserved (off : Nat) (bound : off + 8 ≤ 24) :
      out.mem.read64 (base + BitVec.ofNat 64 off) =
      (sealedHeaderMemory guard).read64 (base + BitVec.ofNat 64 off) := by
    apply word_from_bytes
    intro j fit
    rw [← memory]
    apply copy.outside
    intro i within same
    rw [args, n] at *
    have indices : BitVec.ofNat 64 (off + j) = BitVec.ofNat 64 (24 + i) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      change base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + 24#64 + BitVec.ofNat 64 i at same
      bv_omega
    have eq := congrArg BitVec.toNat indices
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off + j < 2^64 by omega),
      Nat.mod_eq_of_lt (show 24 + i < 2^64 by omega)] at eq
    omega
  have b0 := preserved 0 (by decide)
  have b8 := preserved 8 (by decide)
  have b16 := preserved 16 (by decide)
  simp only [BitVec.add_zero] at b0
  obtain ⟨c, o, l⟩ := prepared_header_words guard
  refine ⟨b0.trans c, b8.trans o, b16.trans (l.trans ?_), ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change (sealed packet.bytes header).size < 2^64; omega)]
    rfl
  · intro i
    have ht : i.val < (inp.reg 12).toNat := by rw [n]; exact i.isLt
    have seen := (copy.copied i.val ht).trans (source ⟨i.val, i.isLt⟩)
    rw [args, BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add] at seen
    exact seen

#print axioms copied_sealed_header

theorem sealed_suffix_byte {packet : ByteList} {header : Header} {base : Addr} {m : Memory}
    (encoding : EncodedByteList m base packet) (matched : MatchingDecode packet.bytes header)
    (i : Fin (sealed packet.bytes header).size) :
    m.read8 (base + BitVec.ofNat 64 packet.offset + BitVec.ofNat 64 header.associated.size +
      BitVec.ofNat 64 i.val) = (sealed packet.bytes header)[i.val]!.toBitVec := by
  obtain ⟨_, _, decoded⟩ := matched
  have fit : header.associated.size + i.val < packet.bytes.size := by
    have h := lt_of_lt_of_eq i.isLt decoded.sealed_size.1
    have ⟨_, _, lower⟩ := decoded.associated_bounds
    omega
  have right : (sealed packet.bytes header)[i.val]! = packet.bytes[header.associated.size + i.val]! := by
    rw [getElem!_pos (sealed packet.bytes header) i.val i.isLt,
      getElem!_pos packet.bytes (header.associated.size + i.val) fit]
    change (packet.bytes.extract header.associated.size packet.bytes.size)[i.val]'_ = _
    rw [ByteArray.getElem_extract]
  rw [right]
  have value := encoding.bytes ⟨header.associated.size + i.val, fit⟩
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using value

#print axioms sealed_suffix_byte
end Discv5.MessageDecrypt.RISCV64
