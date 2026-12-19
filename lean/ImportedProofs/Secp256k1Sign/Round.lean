import ImportedProofs.Secp256k1Sign.Scalar
import ImportedProofs.Secp256k1Sign.Schedule

namespace Discv5.Imported.Secp256k1Sign
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open Secp256k1Verify (order generator)
open Secp256k1PointMul (Affine scalarMul)

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
attribute [local irreducible] Fn.inv Point.mul modularCalls

/-- Arithmetic always gets a canonical nonzero scalar. The admission bit
    remains separate and can suppress a result obtained with scalar one. -/
def admitted (t : Nat) := 0 < t ∧ t < Fn.modulus

instance (t : Nat) : Decidable (admitted t) := by unfold admitted; infer_instance

def operand (t : Nat) : Fn :=
  if h : admitted t then ⟨t,h.2⟩ else 1

theorem operand_valid (t : Nat) : 0 < (operand t).val ∧ (operand t).val < order := by
  refine ⟨?_, (operand t).isLt⟩
  unfold operand
  split
  · exact ‹admitted t›.1
  · decide +kernel

def fromCoordinates (d e k : Fn) (point : Affine) : Option Raw :=
  let (x,y) := point.getD (0,0)
  let r : Fn := Fin.ofNat _ x.val
  let s := modularCalls r.val d.val e.val k.val
  if r.val = 0 ∨ s = 0 then none
  else if order ≤ x.val then some (.error .unrecoverableNonce)
  else some (.ok (r, Fin.ofNat _ s, decide (y.val % 2 = 1)))

private theorem coordinates (d e k : Fn) (positive : 0 < k.val) (point : Point) :
    fromCoordinates d e k (IDVerify.affine point) = classify d e k point := by
  have zero (a : Fn) : a.val = 0 ↔ a = 0 :=
    ⟨fun h => Fin.ext h,fun h => by rw [h]; rfl⟩
  have canon (a : Fn) : (Fin.ofNat Fn.modulus a.val : Fn) = a :=
    Fin.ext (Nat.mod_eq_of_lt a.isLt)
  cases point with
  | infinity =>
    unfold fromCoordinates
    dsimp only [IDVerify.affine,Option.getD]
    split
    · rfl
    · rename_i impossible
      exact (impossible (.inl rfl)).elim
  | affine x y =>
    simp only [fromCoordinates,IDVerify.affine,Option.getD,modular_value _ _ _ _ positive,
      classify,zero,canon]
    rfl

def round (d e : Fn) (t : Nat) : Option Raw :=
  let k := operand t
  let point := scalarMul generator k.val
  let output := fromCoordinates d e k point
  if admitted t then output else none

theorem round_exact (d e : Fn) (t : Nat) : round d e t = candidate d e t := by
  unfold round
  dsimp only
  rw [← generator_mul,coordinates _ _ _ (operand_valid t).1]
  by_cases h : admitted t
  · rw [if_pos h,operand,dif_pos h,candidate]
    unfold admitted at h
    rw [dif_pos h]
  · rw [if_neg h,candidate]
    unfold admitted at h
    rw [dif_neg h]

def evaluate (d e : Fn) : Nat → NonceState → Option Raw → Option Raw
  | 0, _, picked => picked
  | n+1, s, picked =>
    let (t,next) := nonceNext s
    evaluate d e n (nonceReject next) (picked.or (round d e t))

theorem evaluate_scan (d e : Fn) (n : Nat) (s : NonceState) (picked : Option Raw) :
    evaluate d e n s picked = scan d e n s picked := by
  induction n generalizing s picked with
  | zero => rfl
  | succ n ih =>
    rw [evaluate,scan]
    dsimp only
    rw [round_exact,ih]

theorem evaluate_sign (d : Fn) (hash : Vector UInt8 32) (valid : d ≠ 0) :
    normalize (finish (evaluate d (Fin.ofNat _ (hashToInt hash)) MAX_NONCES
      (nonceSeed d hash) none)) = Ecdsa.sign d hash := by
  rw [evaluate_scan,← run_exact,run,if_neg valid]

end Discv5.Imported.Secp256k1Sign
