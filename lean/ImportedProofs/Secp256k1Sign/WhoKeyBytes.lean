import ImportedProofs.Secp256k1Sign.WhoKey
import ImportedProofs.Secp256k1Sign.InitPacked

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 16000
set_option maxHeartbeats 450000
attribute [local irreducible] publicKey ephemeral

variable {m n u : Memory} {p : Address} {i : Input}

theorem octets_iff {len : Nat} {v : Vector UInt8 len} :
    octets m p len = v.toList ↔ PacketEncode.Bytes m p v.toList := by
  constructor
  · intro bytes
    rw [← bytes]
    intro j hj
    simp only [octets,List.getElem_map,List.getElem_range]
  · intro bytes
    apply List.ext_getElem
    · simp [octets]
    · intro j hj hk
      simp only [octets,List.getElem_map,List.getElem_range]
      rw [bytes j hk]

theorem Sample.Effect.to_key {held stack}
    (h : Sample.key.Effect i held stack m n)
    (same : ∀ j < 32, u.read8 (p + BitVec.ofNat 64 j) =
      n.read8 (i.layout.scratch.base + 13096 + BitVec.ofNat 64 j)) :
    octets u p 32 = (keyContext i).key.toList := by
  change octets u p 32 = (ephemeral i).toList
  apply octets_iff.mpr
  exact h.ephemeral_bytes.1.transfer (fun j hj => same j (by simpa only [Vector.length_toList] using hj))

theorem key_output {rc : BitVec 64} {v : Vector UInt8 33}
    (outcome : KeyOutcome i rc (compressedAt m p)) (key : publicKey (ephemeral i) = some v) :
    rc = 0 ∧ PacketEncode.Bytes m p v.toList := by
  unfold KeyOutcome at outcome
  rw [key] at outcome
  change rc = 0 ∧ compressedAt m p = v.toList at outcome
  exact ⟨outcome.1,octets_iff.mp ((Init.compress_octets m p).symm.trans outcome.2)⟩

end Discv5.OnWhoareyou
