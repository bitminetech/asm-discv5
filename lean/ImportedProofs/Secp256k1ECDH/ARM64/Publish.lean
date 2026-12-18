import ImportedProofs.Secp256k1ECDH.ARM64.Arguments
import ImportedProofs.Secp256k1PublicKey.ARM64.Output

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Secp256k1PublicKey (encodeCoordinates)
open Secp256k1PublicKey.ARM64 (publish closeFrame Published compressedAt published_bytes)

theorem publish_code :
    checkStraightLine program 0xb0 publish = true ∧
    checkStraightLine program 0xec closeFrame = true := by decide +kernel

theorem publish_effect (s : State) (align : s.spAligned = true)
    (y : s.mem.canRead (s.sp + 256#64) 8 = true)
    (tag : s.mem.canWrite (s.readReg64 .x20) 1 = true)
    (out : WriteBlock s.mem (s.readReg64 .x20 + 1#64))
    (readX : ReadBlock (s.mem.write8 (s.readReg64 .x20)
      (((s.mem.read64 (s.sp + 256#64) &&& 1#64) ||| 2#64).setWidth 8)) (s.sp + 224#64))
    (xKept : readLimbs (s.mem.write8 (s.readReg64 .x20)
      (((s.mem.read64 (s.sp + 256#64) &&& 1#64) ||| 2#64).setWidth 8)) (s.sp + 224#64) =
      readLimbs s.mem (s.sp + 224#64)) :
    Published s (runDecoded publish s) ∧
    compressedAt (runDecoded publish s).mem (s.readReg64 .x20) =
      encodeCoordinates (readLimbs s.mem (s.sp + 224#64)).value
        (readLimbs s.mem (s.sp + 256#64)).value := by
  have h := Secp256k1PublicKey.ARM64.publish_effect s align y tag out readX xKept
  refine ⟨h, ?_⟩
  rw [h.memory]
  exact published_bytes s

end Discv5.Imported.Secp256k1ECDH.ARM64
