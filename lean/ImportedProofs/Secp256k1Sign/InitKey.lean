import Reference.Discv5Init
import ImportedProofs.Secp256k1Sign.Scalar
import Proofs.Discv5DeriveKeysPoint

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported.Secp256k1PublicKey
open Discv5.Imported.Secp256k1Sign (generator_mul)
open Discv5.Imported.Secp256k1PointDouble (FieldElement)

set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
attribute [local irreducible] Point.mul

variable {c : Config} {d : Fn}

theorem scalar_some (ok : c.scalar = some d) :
    ofBytesBE c.key.toList = d.val ∧ validScalar d.val := by
  unfold Config.scalar at ok
  dsimp only at ok
  split at ok
  · rename_i bound
    cases ok
    exact ⟨rfl,bound⟩
  · cases ok

theorem scalar_none : c.scalar = none ↔ ¬validScalar (ofBytesBE c.key.toList) := by
  unfold Config.scalar
  dsimp only
  split
  · rename_i good
    exact iff_of_false (by simp) (fun h => h good)
  · rename_i bad
    exact iff_of_true rfl bad

theorem finite (ok : c.scalar = some d) :
    ∃ x y, Point.mul d Point.generator = .affine x y := by
  obtain ⟨x,y,product⟩ := valid_generator_multiple (scalar_some ok).2
  rw [generator_affine] at product
  have h := (generator_mul d).trans product
  cases e : Point.mul d Point.generator with
  | infinity => rw [e] at h; cases h
  | affine a b => exact ⟨a,b,rfl⟩

theorem sizes (ok : c.scalar = some d) :
    (Point.mul d Point.generator).encodeCompressed.size = 33 ∧
    (coordinates (Point.mul d Point.generator)).size = 64 := by
  obtain ⟨x,y,p⟩ := finite ok
  rw [p,DeriveKeys.compressed,coordinates,ByteArray.size_extract]
  simp [Point.encodeUncompressed,ByteArray.size,compressed_length,Fp.length_toBytes]

/-- A concrete successful imported public-key call determines both the
    canonical scalar and all 33 bytes consumed by the subsequent calls. -/
theorem public_key {encoded : List UInt8}
    (h : Matches (ofBytesBE c.key.toList) (.valid encoded)) :
    ∃ d, c.scalar = some d ∧ (Point.mul d Point.generator).encodeCompressed.data.toList = encoded := by
  obtain ⟨ok,x,y,prod,bytes⟩ := h
  let d : Fn := ⟨ofBytesBE c.key.toList,ok.2⟩
  have scalar : c.scalar = some d := dif_pos ok
  have eq := (generator_mul d).trans prod
  obtain ⟨a,b,p⟩ := finite scalar
  rw [p] at eq
  change some ((a : FieldElement),(b : FieldElement)) = some (x,y) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨d,scalar,?_⟩
  rw [p,DeriveKeys.compressed,bytes]
  exact List.toList_toArray

end Discv5.Init
