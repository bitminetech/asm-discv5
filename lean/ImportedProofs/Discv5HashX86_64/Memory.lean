import ImportedProofs.Discv5HashX86_64.Restore
import ImportedProofs.Discv5HashX86_64.Repeat

namespace Discv5.Hash.X86_64

open X86 Crypto.X86_64
open Discv5.Copy.X86_64 (readBytes writeBytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem local_write_outside (m : Mem) (base p value : Val) (offset : Nat)
    (bound : offset + 8 ≤ 392) (outside : 392 ≤ (p - base).toNat) :
    (m.writeSize .q (base + BitVec.ofNat 64 offset) value).read p = m.read p := by
  rw [← byteView_read, byteView_write64]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro byte collision
  rw [collision, BitVec.add_assoc, ← BitVec.ofNat_add,
    Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at outside
  omega

theorem local_write_zero_outside (m : Mem) (base p value : Val)
    (outside : 392 ≤ (p - base).toNat) :
    (m.writeSize .q base value).read p = m.read p := by
  simpa using local_write_outside m base p value 0 (by decide) outside

theorem read_word_congr (m m' : Mem) (address : Val)
    (same : ∀ j < 8, m.read (address + BitVec.ofNat 64 j) = m'.read (address + BitVec.ofNat 64 j)) :
    m.readSize .q address = m'.readSize .q address := by
  simpa only [Mem.readSize, Size.bytes] using Mem.readN_congr m m' address 8 same

theorem read_word_after_local_write (m : Mem) (base address value : Val) (offset : Nat)
    (bound : offset + 8 ≤ 392)
    (outside : ∀ j < 8, 392 ≤ (address + BitVec.ofNat 64 j - base).toNat) :
    (m.writeSize .q (base + BitVec.ofNat 64 offset) value).readSize .q address =
      m.readSize .q address := by
  apply read_word_congr
  intro j hj
  exact local_write_outside m base _ value offset bound (outside j hj)

theorem read_word_after_distinct_word (m : Mem) (base value : Val) (rd wr : Nat)
    (rdBound : rd + 8 ≤ 392) (wrBound : wr + 8 ≤ 392)
    (distinct : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) :
    (m.writeSize .q (base + BitVec.ofNat 64 wr) value).readSize
       .q (base + BitVec.ofNat 64 rd) = m.readSize .q (base + BitVec.ofNat 64 rd) := by
  apply read_word_congr
  intro j hj
  rw [← byteView_read, byteView_write64]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro b bad
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at bad
  have a := congrArg (fun point => (point - base).toNat) bad
  change (base + BitVec.ofNat 64 (rd + j) - base).toNat =
    (base + BitVec.ofNat 64 (wr + b.val) - base).toNat at a
  simp only [Crypto.ARM64.Imported.address_delta] at a
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rd+j < 2^64 by omega),
    Nat.mod_eq_of_lt (show wr+b.val < 2^64 by have := b.isLt; omega)] at a
  have := b.isLt
  omega

theorem setup_outside (s : Cpu) (live : s.ms = none) (p : Val)
    (outside : 392 ≤ (p - localBase s).toNat) :
    (setup s).mem.read p = s.mem.read p := by
  rw [setup_memory s live]
  unfold preparedMemory savedMemory
  dsimp only
  repeat' first |
    rw [local_write_zero_outside _ _ _ _ outside] |
    rw [local_write_outside (offset := 8) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 16) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 344) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 352) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 360) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 368) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 376) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 384) _ _ _ _ (by decide) outside]

theorem setup_header (s : Cpu) (live : s.ms = none) :
    let top := localBase s
    let m := (setup s).mem
    m.readSize .q top = 328#64 ∧ m.readSize .q (top + 8#64) = 24#64 ∧
      m.readSize .q (top + 16#64) = s.regs.get .rsi := by
  rw [setup_memory s live]
  unfold preparedMemory
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have left {m : Mem} {v : Val} {w : Nat} (bounds : w + 8 ≤ 392) (gap : 8 ≤ w) :
        (m.writeSize .q (localBase s + BitVec.ofNat 64 w) v).readSize .q (localBase s) =
          m.readSize .q (localBase s) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        read_word_after_distinct_word m (localBase s) v 0 w (by decide) bounds (Or.inl gap)
    rw [left (w := 16) (by decide) (by decide), left (w := 8) (by decide) (by decide)]
    exact read64_write64 _ _ _
  · rw [read_word_after_distinct_word (rd := 8) (wr := 16) _ _ _ (by decide) (by decide) (by decide)]
    exact read64_write64 _ _ _
  · exact read64_write64 _ _ _

end Discv5.Hash.X86_64
