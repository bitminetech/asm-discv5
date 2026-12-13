import ImportedProofs.Secp256k1LiftX.Arithmetic
import ImportedProofs.Secp256k1LiftX.Curve
import ImportedProofs.Secp256k1PointAffine.Arithmetic

namespace Discv5.Imported.Secp256k1Decompress

open Secp256k1LiftX (prime ProjectivePoint liftX montgomeryPoint)
open Secp256k1PointAffine (affine affineCoordinate inverseExponent)
open Crypto.P256.ModPow (decodeMont encodeMont)

def coordinateBytes (value : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat (value >>> (8 * (31 - i)))

def readCoordinate (bytes : List UInt8) : Nat :=
  bytes.foldl (fun value byte => 256 * value + byte.toNat) 0

/-- A successful call publishes x and y as two 32-byte big-endian coordinates. -/
def reference (tag x : Nat) : Option (List UInt8) :=
  (liftX tag x).map fun point => coordinateBytes point.x ++ coordinateBytes point.y

def status : Option (List UInt8) → Nat
  | none => 5
  | some _ => 0

theorem reference_length {tag x : Nat} {bytes : List UInt8} (h : reference tag x = some bytes) :
    bytes.length = 64 := by
  cases run : liftX tag x with
  | none => simp [reference, run] at h
  | some point =>
    simp [reference, run] at h
    rw [← h]
    simp [coordinateBytes]

theorem affine_normalizes {tag x : Nat} {point : ProjectivePoint}
    (h : liftX tag x = some point) :
    let m := montgomeryPoint point
    affine m.x m.y m.z = (point.x, point.y) := by
  obtain ⟨_, xBound, xEq, yBound, zEq, _, _⟩ := Secp256k1LiftX.successful_point tag x point h
  have samePrime : Secp256k1PointAffine.prime = prime := rfl
  have oneLt : 1 < prime := by decide +kernel
  simp only [montgomeryPoint, affine, affineCoordinate, samePrime, zEq,
    Secp256k1LiftX.decode_encode, Nat.mod_eq_of_lt oneLt, one_pow, mul_one, Nat.mod_mod]
  rw [Nat.mod_eq_of_lt (xEq ▸ xBound), Nat.mod_eq_of_lt yBound]

set_option maxRecDepth 8000 in

theorem reference_from_children (tag x : Nat) :
    (liftX tag x).map (fun point =>
      let m := montgomeryPoint point
      let coords := affine m.x m.y m.z
      coordinateBytes coords.1 ++ coordinateBytes coords.2) = reference tag x := by
  unfold reference
  cases run : liftX tag x with
  | none => simp only [Option.map_none]

  | some point =>
    change some (coordinateBytes (affine _ _ _).1 ++ coordinateBytes (affine _ _ _).2) =
      some (coordinateBytes point.x ++ coordinateBytes point.y)
    rw [affine_normalizes run]

theorem reference_success {tag x : Nat} {bytes : List UInt8} (accepted : reference tag x = some bytes) :
    ∃ y < prime, (tag = 2 ∨ tag = 3) ∧ x < prime ∧ y % 2 = tag % 2 ∧
      y ^ 2 % prime = Secp256k1LiftX.rhs x ∧ bytes = coordinateBytes x ++ coordinateBytes y := by
  unfold reference at accepted
  cases outcome : liftX tag x with
  | none => simp [outcome] at accepted
  | some point =>
    obtain ⟨valid, bounded, xEq, yBound, _, parity, curve⟩ :=
      Secp256k1LiftX.successful_point tag x point outcome
    simp only [outcome, Option.map_some, Option.some.injEq] at accepted
    exact ⟨point.y, yBound, valid, bounded, parity, curve, by rw [← accepted, xEq]⟩

theorem reference_accepts (tag x : Nat) :
    (∃ bytes, reference tag x = some bytes) ↔
      (tag = 2 ∨ tag = 3) ∧ x < prime ∧ ∃ y : ZMod prime, y ^ 2 = (x : ZMod prime) ^ 3 + 7 := by
  rw [← Secp256k1LiftX.liftable_iff]
  unfold reference
  cases lifted : liftX tag x with
  | none => simp
  | some point => simp

end Discv5.Imported.Secp256k1Decompress
