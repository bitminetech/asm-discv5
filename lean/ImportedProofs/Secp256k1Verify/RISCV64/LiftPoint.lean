import ImportedProofs.Secp256k1Verify.Point
import ImportedProofs.Secp256k1Verify.RISCV64.PointLocals
import ImportedProofs.Secp256k1Verify.RISCV64.LiftReturn

namespace Discv5.Imported.Secp256k1Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (regionSlice)
open Secp256k1PointDouble (montgomeryPoint prime prime_positive)
open Secp256k1PointAdd (affine)
open Secp256k1PointMul.RISCV64 (pointAt ValueAt)
open Secp256k1LiftX (liftX ProjectivePoint)
open Secp256k1LiftX.RISCV64 (outputPoint outX outY outZ)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 10000

theorem LiftReturned.localPoint {s t : CPU} (ret : LiftReturned s t)
    {p : ProjectivePoint} (key : liftX (inputTag s) (inputX s) = some p) :
    LocalPoint s t 0 ∧
      affine (pointAt t.mem (pointSlot s 0 96).base) = some ((p.x : Secp256k1PointDouble.FieldElement),
        (p.y : Secp256k1PointDouble.FieldElement)) := by
  let m := Secp256k1LiftX.montgomeryPoint p
  have coords := ret.point p key
  have x : ValueAt t.mem (pointSlot s 0 96).base = m.x := by
    change _ = (Secp256k1LiftX.montgomeryPoint p).x
    rw [← coords]
    unfold outputPoint outX
    rw [child_output]
    simp [ValueAt, pointSlot, regionSlice]
    rfl
  have y : ValueAt t.mem ((pointSlot s 0 96).base + 32#64) = m.y := by
    change _ = (Secp256k1LiftX.montgomeryPoint p).y
    rw [← coords]
    unfold outputPoint outY
    rw [child_output]
    rfl
  have z : ValueAt t.mem ((pointSlot s 0 96).base + 64#64) = m.z := by
    change _ = (Secp256k1LiftX.montgomeryPoint p).z
    rw [← coords]
    unfold outputPoint outZ
    rw [child_output]
    rfl
  have found : pointAt t.mem (pointSlot s 0 96).base = montgomeryPoint m.x m.y m.z := by
    change montgomeryPoint (ValueAt t.mem (pointSlot s 0 96).base)
      (ValueAt t.mem ((pointSlot s 0 96).base + 32#64))
      (ValueAt t.mem ((pointSlot s 0 96).base + 64#64)) = _
    rw [x,y,z]
  have math := lift_valid key
  refine ⟨⟨⟨?_,?_,?_⟩,found.symm ▸ math.1⟩, ?_⟩
  · change ValueAt t.mem (pointSlot s 0 96).base < prime
    rw [x]; exact Nat.mod_lt _ prime_positive
  · change ValueAt t.mem ((pointSlot s 0 96).base + 32#64) < prime
    rw [y]; exact Nat.mod_lt _ prime_positive
  · change ValueAt t.mem ((pointSlot s 0 96).base + 64#64) < prime
    rw [z]; exact Nat.mod_lt _ prime_positive
  · rw [found]
    exact math.2

end Discv5.Imported.Secp256k1Verify.RISCV64
