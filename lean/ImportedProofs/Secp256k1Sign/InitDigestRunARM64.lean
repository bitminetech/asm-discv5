import ImportedProofs.Secp256k1Sign.InitPointRunARM64
import ImportedProofs.Secp256k1Sign.InitHashEntryARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f} {s t : State} {a b : Config} {d e : Fn}

abbrev DigestTrace := CallTrace

structure DigestAccess (p : LeafPlan f) (s : State) : Prop where
  grant : InitEntry (f.target p.link .hash) (digestLink p.link f).copy (digestLink p.link f).sha (digestLink p.link f).keccak
    (digestLink p.link f).words (invoke p.link f .hash s)

structure DigestRun (p : LeafPlan f) (s t : State) (a : Config) (d : Fn) (tr : DigestTrace) : Prop where
  site : HashSite f s a d
  scalar : a.scalar = some d
  call : DigestAccess p s ∧ HashCall.Return (f.target p.link .hash) (digestLink p.link f).copy (digestLink p.link f).sha (digestLink p.link f).keccak
    (digestLink p.link f).words (invoke p.link f .hash s) t tr
  post : Hashed f t a d

theorem HashSite.digest_pair (h : HashSite f s a d) (k : HashSite f t b e)
    (ok : a.scalar = some d) (valid : b.scalar = some e)
    (left : DigestAccess p s) (right : DigestAccess p t) :
    ∃ u v tr, DigestRun p s u a d tr ∧ DigestRun p t v b e tr := by
  have first := h.loan left.grant
  have second := k.loan right.grant
  obtain ⟨u,v,tr,x,y⟩ := HashCall.pair first second (h.together k)
  exact ⟨u,v,tr,⟨h,ok,⟨left,x⟩,h.hashed p.space ok first x⟩,
    ⟨k,valid,⟨right,y⟩,k.hashed p.space valid second y⟩⟩

end Discv5.Init.ARM64
