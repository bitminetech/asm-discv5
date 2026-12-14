import ImportedProofs.Discv5ENRDecode.ARM64VerifyMapping
import ImportedProofs.Discv5ENRDecode.ARM64DigestGrants

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Discv5.Imported.Secp256k1Verify.ARM64
  (CurveConstants images orderRecordOffset inverseExponentOffset halfOrderOffset)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

def verifyImageRegion (pc : BitVec 64) : Region := ⟨pc, 0x1418⟩

structure VerifyImageMap (pc link : BitVec 64) (s : State) : Prop where
  aligned : pc.toNat % 8 = 0
  code : ∀ r, (images pc r).CodeLoaded s.mem
  reading : Readable s.mem (verifyImageRegion pc)
  within : ∀ r i, i < (images pc r).code.length →
    (verifyImageRegion pc).Contains ((images pc r).base + BitVec.ofNat 64 i)
  linkAlign : link.toNat % 4 = 0
  outside : ¬ (verifyImageRegion pc).Contains link
  continuation : ∀ r, (images pc r).fetch link = none
  field : DecompressLiterals (pc + 0x320#64) s.mem
  order : VerifyOrderLiterals pc s.mem
  curve : CurveConstants (s.setPC pc)

/-- The lift subroutine reads its field constants at offsets relative to the lift entry. -/
theorem DecompressLiterals.transport {pc : BitVec 64} {size offset : Nat} {m n : Memory}
    (literals : DecompressLiterals (pc + BitVec.ofNat 64 offset) m)
    (valid : (⟨pc, size⟩ : Region).Valid)
    (cells : ∀ a, (⟨pc, size⟩ : Region).Contains a → n.cells a = m.cells a)
    (fits : offset + 0x10b8 ≤ size) :
    DecompressLiterals (pc + BitVec.ofNat 64 offset) n := by
  have limbs (i : Nat) (h : i + 32 ≤ 0x10b8) :
      readLimbs n (pc + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) =
      readLimbs m (pc + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read_limbs_on valid cells (offset + i) (by change offset + i + 32 ≤ size; omega)
  have word : n.read64 (pc + BitVec.ofNat 64 offset + 0xf48#64) =
      m.read64 (pc + BitVec.ofNat 64 offset + 0xf48#64) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read_word_on valid cells (offset + 0xf48) (by change offset + 0xf48 + 8 ≤ size; omega)
  exact ⟨by rw [limbs 0xf28 (by decide)]; exact literals.modulus,
    word.trans literals.inverse,
    by rw [limbs 0xf50 (by decide)]; exact literals.one,
    by rw [limbs 0xf70 (by decide)]; exact literals.r2,
    by rw [limbs 0x1058 (by decide)]; exact literals.seven,
    by rw [limbs 0x1098 (by decide)]; exact literals.exponent⟩

theorem VerifyImageMap.transport {pc link : BitVec 64} {s t : State}
    (h : VerifyImageMap pc link s)
    (cells : ∀ a, (verifyImageRegion pc).Contains a → t.mem.cells a = s.mem.cells a) :
    VerifyImageMap pc link t := by
  have limbs (i : Nat) (hi : i + 32 ≤ 0x1418) :
      readLimbs t.mem (pc + BitVec.ofNat 64 i) = readLimbs s.mem (pc + BitVec.ofNat 64 i) :=
    read_limbs_on h.reading.valid cells i hi
  have word : t.mem.read64 (pc + BitVec.ofNat 64 (orderRecordOffset + 32)) =
      s.mem.read64 (pc + BitVec.ofNat 64 (orderRecordOffset + 32)) :=
    read_word_on h.reading.valid cells _ (by decide : orderRecordOffset + 32 + 8 ≤ 0x1418)
  refine ⟨h.aligned, fun r => codeLoaded_sameCells (h.code r) (fun i hi => cells _ (h.within r i hi)),
    Readable.sameCells h.reading cells, h.within, h.linkAlign, h.outside, h.continuation,
    DecompressLiterals.transport (pc := pc) (offset := 0x320) (size := 0x1418) h.field
      h.reading.valid cells (by decide), ?_, ?_⟩
  · exact ⟨by rw [limbs orderRecordOffset (by decide)]; exact h.order.value, word.trans h.order.word,
      by rw [limbs (orderRecordOffset + 40) (by decide)]; exact h.order.one,
      by rw [limbs (orderRecordOffset + 72) (by decide)]; exact h.order.r2,
      by rw [limbs inverseExponentOffset (by decide)]; exact h.order.exp,
      by rw [limbs halfOrderOffset (by decide)]; exact h.order.lowS⟩
  · have mem : (t.setPC pc).mem = t.mem := rfl
    have address : (t.setPC pc).pc = pc := rfl
    exact ⟨by rw [mem, address, limbs 0x1318 (by decide)]; exact h.curve.gx,
      by rw [mem, address, limbs 0x1338 (by decide)]; exact h.curve.gy,
      by rw [mem, address, limbs 0x1358 (by decide)]; exact h.curve.b3,
      by rw [mem, address, limbs 0x1398 (by decide)]; exact h.curve.exp⟩

theorem DecompressImageMap.transport {pc link : BitVec 64} {m n : Memory}
    (h : DecompressImageMap pc link m)
    (cells : ∀ a, (decompressImageRegion pc).Contains a → n.cells a = m.cells a) :
    DecompressImageMap pc link n := by
  have limbs : readLimbs n (pc + 0x1b48#64) = readLimbs m (pc + 0x1b48#64) :=
    read_limbs_on h.reading.valid cells 0x1b48 (by decide : 0x1b48 + 32 ≤ 0x1b88)
  exact ⟨h.alignment, Readable.sameCells h.reading cells,
    fun r => codeLoaded_sameCells (h.code r) (fun i hi => cells _ (h.within r i hi)), h.within,
    DecompressLiterals.transport (pc := pc) (offset := 0xad0) (size := 0x1b88) h.literals
      h.reading.valid cells (by decide),
    by rw [limbs]; exact h.inverseExponent, h.continuation⟩

end Discv5.ENRDecode.ARM64
