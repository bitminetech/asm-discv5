import ImportedProofs.Secp256k1Sign.InitPointRunX86_64
import ImportedProofs.Secp256k1Sign.InitHashEntryX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Hash.X86_64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f} {s t : Cpu} {a b : Config} {d e : Fn}

abbrev DigestTrace := List Crypto.X86_64.Event

structure DigestAccess (p : LeafPlan f) (s : Cpu) where
  auth : Crypto.Baseline.Authority
  grant : InitEntry (f.target p.link .hash) (digestLink p.link f).sha (digestLink p.link f).keccak
    (digestLink p.link f).sh (digestLink p.link f).kw (invoke p.link f .hash s) 64 auth

structure DigestRun (p : LeafPlan f) (s t : Cpu) (a : Config) (d : Fn) (tr : DigestTrace) : Prop where
  site : HashSite f s a d
  scalar : a.scalar = some d
  call : Nonempty (DigestAccess p s) ∧ ∃ xs, HashCall.Return (f.target p.link .hash) (digestLink p.link f).sha (digestLink p.link f).keccak
    (digestLink p.link f).sh (digestLink p.link f).kw (invoke p.link f .hash s) t xs ∧
    tr = allEvents (f.target p.link .hash) (digestLink p.link f).sha (digestLink p.link f).keccak (invoke p.link f .hash s) 64 xs
  post : Hashed f t a d

theorem HashSite.digest_pair (h : HashSite f s a d) (k : HashSite f t b e)
    (ok : a.scalar = some d) (valid : b.scalar = some e)
    (left : DigestAccess p s) (right : DigestAccess p t) :
    ∃ u v tr, DigestRun p s u a d tr ∧ DigestRun p t v b e tr := by
  have first := h.loan left.grant
  have second := k.loan right.grant
  obtain ⟨u,v,tr,ts,x,y,same⟩ := HashCall.pair first second (h.together k)
  exact ⟨u,v,_,⟨h,ok,⟨⟨left⟩,tr,x,rfl⟩,h.hashed p.space ok first x⟩,
    ⟨k,valid,⟨⟨right⟩,ts,y,same⟩,k.hashed p.space valid second y⟩⟩

end Discv5.Init.X86_64
