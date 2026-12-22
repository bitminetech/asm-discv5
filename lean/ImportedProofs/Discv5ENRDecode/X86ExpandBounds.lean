import Proofs.Secp256k1Decompress.X86Equal
import ImportedProofs.Secp256k1Sign.FetchX86_64

namespace Discv5.ENRDecode.X86_64.Expand

open X86 Crypto.Secp256k1
open Crypto.Keccak256 (byteLength)
open Crypto.Secp256k1.Decompress.X86_64 (liftBase affineBase)

abbrev Routine := Decompress.X86_64.Image
abbrev family := Decompress.X86_64.family
def routineOffset (r : Routine) : Nat := ((family 0).address r).toNat

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

set_option linter.unusedSimpArgs false in
theorem image_address (base : Val) (r : Routine) :
    (family base).address r = base + BitVec.ofNat 64 (routineOffset r) := by
  rcases r with _ | (_ | (_ | _ | _) | _) | (_ | (_ | _))
  all_goals
    simp only [family,Decompress.X86_64.family,liftBase,affineBase,
      LiftX.X86_64.family,LiftX.X86_64.Image.address,LiftX.X86_64.fieldBase,LiftX.X86_64.powerBase,
      PointAffine.X86_64.family,PointAffine.X86_64.Image.address,PointAffine.X86_64.powerBase,
      PointAffine.X86_64.childFamily,ModPow.X86_64.familyAt,BitVec.add_assoc]
    first | rfl | exact (BitVec.add_zero _).symm

theorem image_fits (base : Val) (r : Routine) :
    routineOffset r + byteLength ((family base).bytes r) ≤ 0x2498 := by
  change routineOffset r + byteLength ((family 0).bytes r) ≤ 0x2498
  rcases r with _ | (_ | (_ | _ | _) | _) | (_ | (_ | _))
  all_goals decide +kernel

end Discv5.ENRDecode.X86_64.Expand
