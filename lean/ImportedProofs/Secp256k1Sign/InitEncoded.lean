import ImportedProofs.Secp256k1Sign.InitPublic
import ImportedProofs.Secp256k1PublicKey.ARM64.Output

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported
open Secp256k1PublicKey.ARM64 (compressedAt)
open Secp256k1PublicKey (private_bytes_eq decode_private_at decodePrivate)
open Secp256k1Decompress (readCoordinate coordinateBytes)
open Secp256k1LiftX (liftX)
open Crypto.Kzg.FrFromDigest (digestWords)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
attribute [local irreducible] Point.mul

def tag (d : Fn) := ((Point.mul d Point.generator).encodeCompressed.data.toList.headD 0).toNat
def xCoord (d : Fn) := readCoordinate (Point.mul d Point.generator).encodeCompressed.data.toList.tail
def rawPoint (d : Fn) := (coordinates (Point.mul d Point.generator)).data.toList

variable {a b : Config} {d e : Fn}

theorem Public.same_point (pub : Public a b) (l : a.scalar = some d) (r : b.scalar = some e) :
    tag d = tag e ∧ xCoord d = xCoord e ∧ rawPoint d = rawPoint e := by
  have same := pub.key_bytes l r
  have h := (identity l).1
  rw [same,(identity r).1] at h
  exact ⟨by rw [tag,tag,same],by rw [xCoord,xCoord,same],Option.some.inj h.symm⟩

theorem lifted (ok : a.scalar = some d) :
    ∃ q, liftX (tag d) (xCoord d) = some q ∧ coordinateBytes q.x ++ coordinateBytes q.y = rawPoint d := by
  have h : Secp256k1Decompress.reference (tag d) (xCoord d) = some (rawPoint d) := (identity ok).1
  unfold Secp256k1Decompress.reference at h
  cases result : liftX (tag d) (xCoord d) with
  | none => rw [result] at h; cases h
  | some q =>
    rw [result] at h
    exact ⟨q,rfl,Option.some.inj h⟩

def Encoded (m : Arm64.Memory) (p : BitVec 64) (d : Fn) :=
  compressedAt m p = (Point.mul d Point.generator).encodeCompressed.data.toList

theorem Encoded.values {m p} (h : Encoded m p d) :
    (m.read8 p).toNat = tag d ∧ readCoordinate (octets m (p+1) 32) = xCoord d ∧
    (digestWords m (p+1)).value = xCoord d := by
  unfold Encoded at h
  rw [tag,xCoord,← h,compressedAt,private_bytes_eq,decode_private_at,decodePrivate,private_bytes_eq]
  exact ⟨rfl,rfl,rfl⟩

end Discv5.Init
