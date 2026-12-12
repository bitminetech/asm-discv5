import ImportedProofs.Discv5SendWhoareyouX86_64.Calls
import ImportedProofs.Discv5ReseedX86_64.Memory

namespace Discv5.SendWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView_read byteView_write64 read64_write64)
open Discv5.Reseed.X86_64 (read_word_congr)

set_option maxRecDepth 16384

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem write_byte_outside (m : Mem) (address value p : Val)
    (outside : 8 ≤ (p - address).toNat) :
    (m.writeSize .q address value).read p = m.read p := by
  rw [← byteView_read, byteView_write64]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro byte collision
  rw [collision, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat] at outside
  have fit := byte.isLt
  omega

theorem write_word_outside (m : Mem) (writeAt value readAt : Val)
    (outside : ∀ i < 8, 8 ≤ (readAt + BitVec.ofNat 64 i - writeAt).toNat) :
    (m.writeSize .q writeAt value).readSize .q readAt = m.readSize .q readAt := by
  apply read_word_congr
  intro i hi
  exact write_byte_outside m writeAt value _ (outside i hi)

theorem other_word (m : Mem) (base value : Val) (readOff writeOff : Nat)
    (boundedRead : readOff + 8 ≤ 2^64) (boundedWrite : writeOff + 8 ≤ 2^64)
    (apart : readOff + 8 ≤ writeOff ∨ writeOff + 8 ≤ readOff) :
    (m.writeSize .q (base + BitVec.ofNat 64 writeOff) value).readSize .q
      (base + BitVec.ofNat 64 readOff) = m.readSize .q (base + BitVec.ofNat 64 readOff) := by
  apply read_word_congr
  intro j hj
  rw [← byteView_read, byteView_write64]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro byte collision
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at collision
  have offsets := congrArg (fun p => (p - base).toNat) collision
  change ((base + BitVec.ofNat 64 (readOff + j)) - base).toNat =
    ((base + BitVec.ofNat 64 (writeOff + byte.val)) - base).toNat at offsets
  have hb := byte.isLt
  simp only [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show readOff + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show writeOff + byte.val < 2^64 by omega)] at offsets
  omega

theorem header_outside (s : Cpu) (p : Val)
    (stack : ∀ i ∈ ([8, 16, 24, 32, 40, 48] : List Nat),
      8 ≤ (p - (s.regs.get .rsp - BitVec.ofNat 64 i)).toNat)
    (temp : ∀ i ∈ ([0, 8, 16, 80, 88, 96] : List Nat),
      8 ≤ (p - (s.regs.get .rdi + 11016#64 + BitVec.ofNat 64 i)).toNat) :
    (maskMetadata s).read p = s.mem.read p := by
  have zero := temp 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at zero
  unfold maskMetadata savedMemory
  dsimp only
  rw [write_byte_outside _ _ _ _ (temp 88 (by decide)),
      write_byte_outside _ _ _ _ (temp 80 (by decide)),
      write_byte_outside _ _ _ _ (temp 96 (by decide)),
      write_byte_outside _ _ _ _ (temp 8 (by decide)),
      write_byte_outside _ _ _ _ zero,
      write_byte_outside _ _ _ _ (temp 16 (by decide)),
      write_byte_outside _ _ _ _ (stack 48 (by decide)),
      write_byte_outside _ _ _ _ (stack 40 (by decide)),
      write_byte_outside _ _ _ _ (stack 32 (by decide)),
      write_byte_outside _ _ _ _ (stack 24 (by decide)),
      write_byte_outside _ _ _ _ (stack 16 (by decide)),
      write_byte_outside _ _ _ _ (stack 8 (by decide))]

theorem packet_outside (s : Cpu) (p : Val)
    (off : ∀ i ∈ ([0, 8, 16] : List Nat),
      8 ≤ (p - (s.regs.get .r15 + 6776#64 + BitVec.ofNat 64 i)).toNat) :
    (packetMetadata s).read p = s.mem.read p := by
  have zero := off 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at zero
  unfold packetMetadata
  dsimp only
  rw [write_byte_outside _ _ _ _ (off 8 (by decide)),
      write_byte_outside _ _ _ _ zero,
      write_byte_outside _ _ _ _ (off 16 (by decide))]

theorem metadata_projection (s : Cpu) :
    let tmp := s.regs.get .rdi + 11016#64
    let m := maskMetadata s
    m.readSize .q tmp = 72#64 ∧
      m.readSize .q (tmp + 8#64) = 24#64 ∧
      m.readSize .q (tmp + 16#64) = 47#64 ∧
      m.readSize .q (tmp + 80#64) = 72#64 ∧
      m.readSize .q (tmp + 88#64) = 24#64 ∧
      m.readSize .q (tmp + 96#64) = 0#64 := by
  let tmp := s.regs.get .rdi + 11016#64
  have disjoint (m : Mem) (r w : Nat) (value : Val)
      (rfit : r + 8 ≤ 104) (wfit : w + 8 ≤ 104) (apart : r + 8 ≤ w ∨ w + 8 ≤ r) :
      (m.writeSize .q (tmp + BitVec.ofNat 64 w) value).readSize .q (tmp + BitVec.ofNat 64 r) =
        m.readSize .q (tmp + BitVec.ofNat 64 r) :=
    other_word m tmp value r w (by omega) (by omega) apart
  have word (m : Mem) (off : Nat) (v : Val) :
      (m.writeSize .q (tmp + BitVec.ofNat 64 off) v).readSize .q (tmp + BitVec.ofNat 64 off) = v :=
    read64_write64 m _ v
  let atOff (off : Nat) := tmp + BitVec.ofNat 64 off
  let m := ((((((savedMemory s).writeSize .q (atOff 16) 47).writeSize .q (atOff 0) 72).writeSize .q
    (atOff 8) 24).writeSize .q (atOff 96) 0).writeSize .q (atOff 80) 72).writeSize .q (atOff 88) 24
  have eq : maskMetadata s = m := by
    dsimp only [m, atOff, maskMetadata]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  change (maskMetadata s).readSize .q tmp = 72#64 ∧
    (maskMetadata s).readSize .q (atOff 8) = 24#64 ∧
    (maskMetadata s).readSize .q (atOff 16) = 47#64 ∧
    (maskMetadata s).readSize .q (atOff 80) = 72#64 ∧
    (maskMetadata s).readSize .q (atOff 88) = 24#64 ∧
    (maskMetadata s).readSize .q (atOff 96) = 0#64
  rw [eq]
  have atZero : atOff 0 = tmp := by simp [atOff]
  rw [← atZero]
  dsimp only [m, atOff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint _ 0 88 _ (by decide) (by decide) (by decide),
      disjoint _ 0 80 _ (by decide) (by decide) (by decide),
      disjoint _ 0 96 _ (by decide) (by decide) (by decide),
      disjoint _ 0 8 _ (by decide) (by decide) (by decide), word]
    rfl
  · rw [disjoint _ 8 88 _ (by decide) (by decide) (by decide),
      disjoint _ 8 80 _ (by decide) (by decide) (by decide),
      disjoint _ 8 96 _ (by decide) (by decide) (by decide), word]
    rfl
  · rw [disjoint _ 16 88 _ (by decide) (by decide) (by decide),
      disjoint _ 16 80 _ (by decide) (by decide) (by decide),
      disjoint _ 16 96 _ (by decide) (by decide) (by decide),
      disjoint _ 16 8 _ (by decide) (by decide) (by decide),
      disjoint _ 16 0 _ (by decide) (by decide) (by decide), word]
    rfl
  · rw [disjoint _ 80 88 _ (by decide) (by decide) (by decide), word]
    rfl
  · exact word _ 88 24
  · rw [disjoint _ 96 88 _ (by decide) (by decide) (by decide),
      disjoint _ 96 80 _ (by decide) (by decide) (by decide), word]
    rfl

theorem call_stack_frame (s : Cpu) (target p : Val)
    (outside : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat) :
    (called s target).mem.read p = s.mem.read p :=
  write_byte_outside _ _ _ _ outside

theorem call_stack_word (s : Cpu) (target p : Val)
    (outside : ∀ i < 8,
      8 ≤ (p + BitVec.ofNat 64 i - (s.regs.get .rsp - 8#64)).toNat) :
    (called s target).mem.readSize .q p = s.mem.readSize .q p :=
  write_word_outside _ _ _ _ outside

theorem packet_count (s : Cpu) (live : s.ms = none) :
    (Fragment.iv.run s).mem.readSize .q (s.regs.get .r15 + 6776#64 + 16#64) = 63#64 := by
  rw [iv_memory s live]
  unfold packetMetadata
  let base := s.regs.get .r15 + 6776#64
  have noZero (m : Mem) :
      (m.writeSize .q base 1304#64).readSize .q (base + 16#64) =
        m.readSize .q (base + 16#64) := by
    simpa only [BitVec.add_zero] using
      (other_word m base 1304#64 16 0 (by decide) (by decide) (by decide))
  rw [other_word _ base 24#64 16 8 (by decide) (by decide) (by decide), noZero, read64_write64]

end Discv5.SendWhoareyou.X86_64
