import ImportedProofs.Secp256k1PointMul.Reference
import ImportedProofs.Secp256k1PointAffine.Arithmetic

namespace Discv5.Imported.Secp256k1PublicKey

open Secp256k1PointDouble (FieldElement Point Valid prime montgomeryPoint montgomeryDecode)
open Secp256k1PointAdd (affine)
open Secp256k1PointMul (scalarMul)

def order : Nat :=
  0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

def generatorX : Nat :=
  0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

def generatorY : Nat :=
  0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

def generator : Point FieldElement := ⟨generatorX, generatorY, 1⟩

def generatorXM : Nat :=
  0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097

def generatorYM : Nat :=
  0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2

def generatorZM : Nat := 0x1000003d1

def validScalar (d : Nat) : Prop := 0 < d ∧ d < order

instance (d : Nat) : Decidable (validScalar d) :=
  inferInstanceAs (Decidable (0 < d ∧ d < order))

def decodePrivate (input : Fin 32 → UInt8) : Nat :=
  (List.ofFn input).foldl (fun acc byte => 256 * acc + byte.toNat) 0

def encodeCoordinates (x y : Nat) : List UInt8 :=
  UInt8.ofNat (2 + y % 2) ::
    List.ofFn (fun i : Fin 32 => UInt8.ofNat (x / 256 ^ (31 - i.val)))

/-- The pinned public-key contract permits the caller to observe key validity,
and, on success, the compressed affine point. -/
inductive Outcome
  | invalid
  | valid (encoded : List UInt8)
  deriving DecidableEq

def Outcome.status : Outcome → UInt64
  | .invalid => 4
  | .valid _ => 0

/-- Mathematical result relation, with a valid input required to yield a finite point. -/
def Matches (d : Nat) (out : Outcome) : Prop :=
  match out with
  | .invalid => ¬ validScalar d
  | .valid encoded =>
      validScalar d ∧ ∃ x y : FieldElement,
        scalarMul (some (generatorX, generatorY)) d = some (x, y) ∧
        encoded = encodeCoordinates x.val y.val

theorem generator_valid : Valid generator := by
  constructor
  · unfold Secp256k1PointDouble.OnCurve
    decide +kernel
  · exact Or.inr (Or.inr one_ne_zero)

theorem generator_affine : affine generator = some ((generatorX : FieldElement), (generatorY : FieldElement)) := by
  simp [affine, generator]

theorem generator_reduced :
    generatorXM < prime ∧ generatorYM < prime ∧ generatorZM < prime := by
  decide +kernel

theorem generator_decode :
    montgomeryPoint generatorXM generatorYM generatorZM = generator := by
  have hx : montgomeryDecode generatorXM = (generatorX : FieldElement) := by decide +kernel
  have hy : montgomeryDecode generatorYM = (generatorY : FieldElement) := by decide +kernel
  have hz : montgomeryDecode generatorZM = 1 := by decide +kernel
  simp only [montgomeryPoint, generator, hx, hy, hz]

theorem compressed_length (x y : Nat) : (encodeCoordinates x y).length = 33 := by
  simp [encodeCoordinates]

theorem invalid_same_status {d e : Nat} (hd : ¬ validScalar d) (he : ¬ validScalar e) :
    Matches d .invalid ∧ Matches e .invalid := ⟨hd, he⟩

end Discv5.Imported.Secp256k1PublicKey
