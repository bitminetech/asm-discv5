import ImportedProofs.Secp256k1LiftX.Curve
import ImportedProofs.Secp256k1PointMul.Reference

namespace Discv5.Imported.Secp256k1Verify

open Secp256k1PointDouble (FieldElement Point)
open Secp256k1PointAdd (groupAdd)
open Secp256k1PointMul (Affine scalarMul)
open Secp256k1LiftX (liftX)

def order : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

def halfOrder : Nat := (order - 1) / 2

def generatorX : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

def generatorY : Nat := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

def generator : Affine := some ((generatorX : FieldElement), (generatorY : FieldElement))

def signatureAllowed (r s : Nat) : Bool :=
  decide (0 < r ∧ r < order ∧ 0 < s ∧ s ≤ halfOrder)

/-- SEC 1 §4.1.4 with the supplier's low-S check and 256-bit prehash input.
The two scalars are the canonical natural representatives modulo the group order. -/
def verificationPoint (q : Affine) (u₁ u₂ : Nat) : Affine :=
  groupAdd (scalarMul generator u₁) (scalarMul q u₂)

def checkPoint (r : Nat) : Affine → Bool
  | none => false
  | some (x, _) => decide (x.val % order = r)

def readBigEndian (bytes : List UInt8) : Nat :=
  bytes.foldl (fun value byte => 256 * value + byte.toNat) 0

structure Input where
  tag : Nat
  x : Nat
  hash : Nat
  r : Nat
  s : Nat

def inputOfBytes (key hash signature : List UInt8) : Input :=
  ⟨(key.headD 0).toNat, readBigEndian key.tail, readBigEndian hash,
    readBigEndian (signature.take 32), readBigEndian (signature.drop 32)⟩

inductive Result
  | invalidKey
  | checked (valid : Bool)
  deriving DecidableEq

def Result.status : Result → Nat
  | .invalidKey => 5
  | .checked _ => 0

def Result.output : Result → Option (List UInt8)
  | .invalidKey => none
  | .checked valid => some ((if valid then 1 else 0) :: List.replicate 7 0)

theorem Result.output_size {result : Result} {bytes : List UInt8}
    (h : result.output = some bytes) : bytes.length = 8 := by
  cases result with
  | invalidKey => simp [Result.output] at h
  | checked valid =>
    simp only [Result.output, Option.some.injEq] at h
    rw [← h]
    cases valid <;> decide

end Discv5.Imported.Secp256k1Verify
