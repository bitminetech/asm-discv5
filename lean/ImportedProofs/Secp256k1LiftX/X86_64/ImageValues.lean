import ImportedProofs.Secp256k1LiftX.X86_64.WrapperView

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

theorem Invocation.image_qword {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (path : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s trace t)
    {off : Nat} (fit : off + 8 ≤ 0x14e8) :
    t.mem.readSize .q (s.rip + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.rip + BitVec.ofNat 64 off) := by
  unfold Mem.readSize
  apply Mem.readN_congr
  intro i inWord
  have hi : i < 8 := inWord
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.image_unchanged path
    (caller_region_contains_offset (linkedImage s) h.image (off + i) (by change _ < 0x14e8; omega))

theorem Invocation.image_limbs {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (path : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s trace t)
    {off : Nat} (fit : off + 32 ≤ 0x14e8) :
    readLimbs t.mem (s.rip + BitVec.ofNat 64 off) = readLimbs s.mem (s.rip + BitVec.ofNat 64 off) := by
  unfold readLimbs
  simp only [BitVec.add_assoc]
  have q0 := h.image_qword path (off := off) (by omega)
  have q8 := h.image_qword path (off := off + 8) (by omega)
  have q16 := h.image_qword path (off := off + 16) (by omega)
  have q24 := h.image_qword path (off := off + 24) (by omega)
  rw [BitVec.ofNat_add] at q8 q16 q24
  rw [q0, q8, q16, q24]

end Discv5.Imported.Secp256k1LiftX.X86_64
