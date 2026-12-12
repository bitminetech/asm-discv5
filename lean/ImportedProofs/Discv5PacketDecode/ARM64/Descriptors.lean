import ImportedProofs.Discv5PacketDecode.ARM64.MaskCopyResult

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 12000

theorem outside_slots (base : Addr) (off count width delta : Nat)
    (apart : off + count ≤ delta ∨ delta + width ≤ off)
    (first : off + count ≤ 2^64) (second : delta + width ≤ 2^64)
    (i : Nat) (inside : i < count) :
    ¬Within (base + BitVec.ofNat 64 delta) width (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rintro ⟨j, index, equal⟩
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at equal
  have address : BitVec.ofNat 64 (off + i) = BitVec.ofNat 64 (delta + j) := by bv_omega
  have point := congrArg BitVec.toNat address
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + i < 2^64),
    Nat.mod_eq_of_lt (by omega : delta + j < 2^64)] at point
  omega

theorem listHeader_fields (m : Memory) (base size count : Addr) :
    (listHeader m base size count).read64 base = size ∧
      (listHeader m base size count).read64 (base + 8#64) = 24#64 ∧
      (listHeader m base size count).read64 (base + 16#64) = count := by
  let counted := m.write64 (base + 16#64) count
  let sized := counted.write64 base size
  have sizeStable : ∀ i < 8, ¬Within (base + 8#64) 8 (base + BitVec.ofNat 64 i) := by
    intro i hi
    simpa only [BitVec.add_zero] using outside_slots base 0 8 8 8 (by decide) (by decide) (by decide) i hi
  have countStable : ∀ i < 8, ¬Within base 8 (base + 16#64 + BitVec.ofNat 64 i) := by
    intro i hi
    simpa only [BitVec.add_zero] using outside_slots base 16 8 8 0 (by decide) (by decide) (by decide) i hi
  refine ⟨(read64_write64_disjoint sized _ _ _ sizeStable).trans (read64_write64 counted _ _),
    read64_write64 sized _ _, ?_⟩
  exact (read64_write64_disjoint sized _ _ _ (outside_slots base 16 8 8 8 (by decide) (by decide) (by decide))).trans
    ((read64_write64_disjoint counted _ _ _ countStable).trans (read64_write64 m _ _))

theorem maskMemory_fields (s : State) (packet : ByteList) :
    let m := maskMemory s packet
    let b := localBase s
    m.read64 b = 520#64 ∧ m.read64 (b + 8#64) = 24#64 ∧
      m.read64 (b + 16#64) = selectedSize s packet ∧ m.read64 (b + 520#64) = 520#64 := by
  let b := localBase s
  let iv := (((Crypto.HMACSHA256.ARM64.frameMem s 96#64).write64 (s.readReg64 .x2)
    (s.mem.read64 (packetPayload s packet))).write64 (s.readReg64 .x2 + 8#64)
    (s.mem.read64 (packetPayload s packet + 8#64)))
  let first := listHeader iv b 520#64 (selectedSize s packet)
  let both := listHeader first (b + 520#64) 520#64 0#64
  have fields := listHeader_fields iv b 520#64 (selectedSize s packet)
  have preserved (off : Nat) (inside : off + 8 ≤ 24) :
      both.read64 (b + BitVec.ofNat 64 off) = first.read64 (b + BitVec.ofNat 64 off) := by
    have sep (delta : Nat) (later : 520 ≤ delta) (fits : delta + 8 ≤ 1040) :
        ∀ i < 8, ¬Within (b + BitVec.ofNat 64 delta) 8
          (b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
      outside_slots b off 8 8 delta (.inl (by omega)) (by omega) (by omega)
    unfold both listHeader
    simp only [BitVec.add_assoc, show 520#64 + 8#64 = 528#64 by decide,
      show 520#64 + 16#64 = 536#64 by decide]
    repeat rw [read64_write64_disjoint]
    · exact sep 536 (by decide) (by decide)
    · exact sep 520 (by decide) (by decide)
    · exact sep 528 (by decide) (by decide)
  exact ⟨(show both.read64 b = first.read64 b by simpa using preserved 0 (by decide)).trans fields.1,
    (preserved 8 (by decide)).trans fields.2.1, (preserved 16 (by decide)).trans fields.2.2,
    (listHeader_fields first (b + 520#64) 520#64 0#64).1⟩

private theorem masked_target_base (s : State) (packet : ByteList) :
    (maskedTarget s packet).base = localBase s + 24#64 := by
  rw [local_base_eq, BitVec.add_assoc]
  rfl

theorem mask_copy_descriptors (s t : State) (packet : ByteList)
    (cells : ∀ p, ¬(maskedTarget s packet).Contains p → t.mem.cells p = (maskMemory s packet).cells p) :
    let b := localBase s
    t.mem.read64 b = 520#64 ∧ t.mem.read64 (b + 8#64) = 24#64 ∧
      t.mem.read64 (b + 16#64) = selectedSize s packet ∧ t.mem.read64 (b + 520#64) = 520#64 := by
  have count : (masked packet.bytes).length ≤ 496 := by rw [masked_length]; exact Nat.min_le_left _ _
  have copyNo (off : Nat) (apart : off + 8 ≤ 24 ∨ 520 ≤ off) (bound : off ≤ 520) :
      t.mem.read64 (localBase s + BitVec.ofNat 64 off) =
        (maskMemory s packet).read64 (localBase s + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    apply cells
    intro within
    have inRange := region_within within
    rw [masked_target_base] at inRange
    exact outside_slots (localBase s) off 8 (masked packet.bytes).length 24
      (apart.imp id (by omega)) (by omega) (by omega) _ i.isLt inRange
  obtain ⟨capacity, offset, bytes, out⟩ := maskMemory_fields s packet
  refine ⟨?_, (copyNo 8 (by decide) (by decide)).trans offset,
    (copyNo 16 (by decide) (by decide)).trans bytes, (copyNo 520 (by decide) (by decide)).trans out⟩
  exact (show t.mem.read64 (localBase s) = (maskMemory s packet).read64 (localBase s) by
    simpa using copyNo 0 (by decide) (by decide)).trans capacity

end Discv5.PacketDecode.ARM64
