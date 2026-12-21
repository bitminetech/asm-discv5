import ImportedProofs.Secp256k1Sign.InitPoint

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported
open Secp256k1Decompress (coordinateBytes readCoordinate reference_success reference_accepts)
open Secp256k1LiftX (prime rhs)

set_option maxRecDepth 24000
set_option maxHeartbeats 2100000
attribute [local irreducible] Point.mul Secp256k1Decompress.reference

local instance : Fact (Nat.Prime prime) := ⟨Secp256k1LiftX.prime_is_prime⟩
local instance : NeZero prime := ⟨Secp256k1LiftX.prime_pos.ne'⟩

private theorem canonical (x y : ZMod prime) (z : Nat) (bounded : z < prime)
    (parity : z % 2 = y.val % 2) (onCurve : y ^ 2 = x ^ 3 + 7)
    (square : z ^ 2 % prime = rhs x.val) : z = y.val := by
  have eq : (z : ZMod prime) ^ 2 = y ^ 2 := by
    have h := congrArg (fun n : Nat => (n : ZMod prime)) square
    dsimp only at h
    rw [rhs,ZMod.natCast_mod,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_add,Nat.cast_pow,
      ZMod.natCast_zmod_val] at h
    rw [onCurve]
    exact h
  have val : (z : ZMod prime).val = z := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt bounded]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with same | opp
  · rw [← val,same]
  by_cases zero : y = 0
  · rw [← val,opp,zero,neg_zero]
  rw [opp,ZMod.neg_val,if_neg zero] at val
  have odd : prime % 2 = 1 := by decide +kernel
  have lt := ZMod.val_lt y
  omega

def decompress (bytes : List UInt8) :=
  Secp256k1Decompress.reference (bytes.headD 0).toNat (readCoordinate bytes.tail)

theorem affine_decompress (x y : Fp) (valid : (Point.affine x y).isOnCurve = true) :
    decompress (Point.affine x y).encodeCompressed.data.toList =
      some (coordinates (.affine x y)).data.toList := by
  have eq : (y : ZMod prime)^2 = (x : ZMod prime)^3 + 7 := by
    have accepted := (IDVerify.affine_onCurve x y).mp valid
    rw [WeierstrassCurve.Affine.equation_iff] at accepted
    simpa only [Secp256k1PublicKey.curve,zero_mul,add_zero] using accepted
  let tag : UInt8 := if y.val % 2 = 0 then 2 else 3
  have tagOK : (tag.toNat = 2 ∨ tag.toNat = 3) ∧ tag.toNat % 2 = y.val % 2 := by
    unfold tag
    split
    · exact ⟨Or.inl rfl,by change 0 = _; omega⟩
    · exact ⟨Or.inr rfl,by change 1 = _; omega⟩
  obtain ⟨bytes,decoded⟩ := (reference_accepts tag.toNat x.val).mpr
    ⟨tagOK.1,x.isLt,y,by
      have hx : (x.val : ZMod prime) = x := by
        apply ZMod.val_injective prime
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show x.val < prime from x.isLt)]
        rfl
      rw [hx]
      exact eq⟩
  obtain ⟨z,bound,_,_,parity,square,encoded⟩ := reference_success decoded
  have same := canonical x y z bound (parity.trans tagOK.2) eq square
  rw [encoded,same] at decoded
  rw [raw,decompress,Point.encodeCompressed,List.toList_toArray,List.tail_cons,(coordinate x).1]
  exact decoded

theorem identity {c : Config} {d : Fn} (ok : c.scalar = some d) :
    let p := Point.mul d Point.generator
    decompress p.encodeCompressed.data.toList = some (coordinates p).data.toList ∧
    Hash.reference 1 (coordinates p) = (0,EthLib.Cryptography.Hash.Keccak.keccak256 (coordinates p)) := by
  have valid := IDVerify.mul_valid d (p := Point.generator) (by decide +kernel)
  obtain ⟨x,y,p⟩ := finite ok
  rw [p] at valid ⊢
  exact ⟨affine_decompress x y valid,Hash.reference_keccak _ _ (by decide)⟩

end Discv5.Init
