import ImportedProofs.Secp256k1PointDouble.RISCV64.Geometry
import Proofs.P256ModPow.RISCVCopyAccess
import Proofs.X25519Invert.RISCV64Copy

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (copyPrefix)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

theorem capture_shape : entry.drop 19 = copyPrefix 11 2 0 0 4 2 12 := by decide +kernel

theorem publish_shape : leave.take 24 = copyPrefix 2 9 192 0 2 4 12 := by decide +kernel

theorem copied_value {before after : Memory} {dst src : Addr} {offset : Nat}
    (memory : after = writeWords before dst
      (fun i => before.read64 (src + BitVec.ofNat 64 (offset + 8 * i))) 12)
    (index : Nat) (fits : index + 4 ≤ 12) :
    ValueAt after (dst + BitVec.ofNat 64 (8 * index)) =
      ValueAt before (src + BitVec.ofNat 64 (offset + 8 * index)) := by
  have word (i : Nat) (hi : i < 12) :
      after.read64 (dst + BitVec.ofNat 64 (8 * i)) =
        before.read64 (src + BitVec.ofNat 64 (offset + 8 * i)) := by
    rw [memory]
    exact writeWords_word _ _ _ 12 i hi (by decide)
  have next (i : Nat) (hi : i < 4) :
      after.read64 (dst + BitVec.ofNat 64 (8 * index) + BitVec.ofNat 64 (8 * i)) =
        before.read64 (src + BitVec.ofNat 64 (offset + 8 * index) + BitVec.ofNat 64 (8 * i)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show 8 * index + 8 * i = 8 * (index + i) by omega,
      show offset + 8 * index + 8 * i = offset + 8 * (index + i) by omega]
    exact word _ (by omega)
  unfold ValueAt readLimbs
  rw [word _ (by omega), next 1 (by decide), next 2 (by decide), next 3 (by decide)]

end Discv5.Imported.Secp256k1PointDouble.RISCV64
