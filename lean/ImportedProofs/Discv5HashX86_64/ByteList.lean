import ImportedProofs.Discv5HashX86_64.KeccakGrants

namespace Discv5.Hash.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Reference (ByteList)

def messageAt (s : Cpu) (n : Nat) : ByteList :=
  ⟨328, 24, ⟨(List.range n).map (fun i => UInt8.ofBitVec (s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i))) |>.toArray⟩⟩

@[simp] theorem message_size (s : Cpu) (n : Nat) : (messageAt s n).bytes.size = n := by
  simp [messageAt, ByteArray.size]

theorem message_layout (s : Cpu) (n : Nat) (capacity : n ≤ 304) :
    (messageAt s n).WellFormed := by
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 328 ∧ (messageAt s n).bytes.size ≤ 328 - 24
  simpa only [message_size] using (show 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 328 ∧ n ≤ 328 - 24 from
    ⟨by decide, by decide, by decide, capacity⟩)

theorem prepared_byte_list (s : Cpu) (n : Nat) (capacity : n ≤ 304)
    (live : s.ms = none) (count : s.regs.get .rsi = BitVec.ofNat 64 n)
    (sourceOutside : ∀ i < n, 392 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i - localBase s).toNat) :
    EncodedByteList (byteView (copiedMemory s n)) (localBase s) (messageAt s n) := by
  have same (off : Nat) (inside : off + 8 ≤ 24) :
      (copiedMemory s n).readSize .q (localBase s + BitVec.ofNat 64 off) =
        (setup s).mem.readSize .q (localBase s + BitVec.ofNat 64 off) := by
    apply read_word_congr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact payload_preserves_stack s n capacity (off+j) (by omega) (.inl (by omega))
  obtain ⟨size, offset, length⟩ := setup_header s live
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← byteView_read64]
    have eq : (copiedMemory s n).readSize .q (localBase s) = (setup s).mem.readSize .q (localBase s) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same 0 (by decide)
    exact eq.trans size
  · rw [← byteView_read64, same 8 (by decide)]
    exact offset
  · rw [← byteView_read64, same 16 (by decide), length, count, message_size]
  · intro i
    have inside : i.val < n := by simpa using i.isLt
    rw [byteView_read]
    change (copiedMemory s n).read (localBase s + BitVec.ofNat 64 (24 + i.val)) = _
    rw [copied_payload s live n capacity sourceOutside i.val inside]
    rw [getElem!_pos _ i.val i.isLt]
    change _ = (((List.range n).map (fun j => UInt8.ofBitVec (s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j)))).toArray[i.val]'(by simpa using inside)).toBitVec
    simp

theorem push_before_byte_list (m : Mem) (base ret p : Val)
    (outside : 8 ≤ (p - (base - 8#64)).toNat) :
    (m.writeSize .q (base - 8#64) ret).read p = m.read p := by
  rw [← byteView_read, Crypto.X86_64.byteView_write64]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro byte collision
  rw [collision, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := byte.isLt; omega)] at outside
  have := byte.isLt
  omega

set_option maxHeartbeats 2500000 in
theorem pushed_byte_list {m : Mem} {base ret : Val} {message : ByteList}
    (encoded : EncodedByteList (byteView m) base message)
    (layout : message.WellFormed) (capacity : message.size ≤ 328)
    (valid : (⟨base, 328⟩ : Crypto.Baseline.Region).Valid) :
    EncodedByteList (byteView (m.writeSize .q (base - 8#64) ret)) base message := by
  apply encoded.preserved layout capacity valid
  intro p inside
  obtain ⟨lo, hi⟩ := inside
  change base.toNat ≤ p.toNat at lo
  change p.toNat < base.toNat + 328 at hi
  have offset : p - base = BitVec.ofNat 64 (p.toNat - base.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le lo, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := p.isLt; omega)]
  have short : p.toNat - base.toNat + 8 < 2^64 := by omega
  have dist : p - (base - 8#64) = BitVec.ofNat 64 (p.toNat - base.toNat + 8) := by
    rw [show p - (base - 8#64) = p - base + 8#64 by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl,
      offset, BitVec.ofNat_add]
  have noWrap : 8 ≤ (p - (base - 8#64)).toNat := by
    rw [dist, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short]
    omega
  unfold byteView Arm64.Memory.ofFn
  dsimp only
  rw [push_before_byte_list m base ret p noWrap]

end Discv5.Hash.X86_64
