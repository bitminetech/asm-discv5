import ImportedProofs.Secp256k1Sign.InitPointRunRISCV64
import ImportedProofs.Secp256k1Sign.InitHashEntryRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Hash.RISCV64
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f} {s t : CPU} {a b : Config} {d e : Fn}

abbrev DigestTrace := List Crypto.RISCV64.Access

structure DigestAccess (p : LeafPlan f) (s : CPU) where
  base : f.base = linkedAddress p.link
  m : RegisterMachine
  view : VirtualState p.layout m (invoke p.link f .hash s)
  grant : InitNativeEntry (hashLayout p.layout (invoke p.link f .hash s)) p.copy.ordinary p.copy
    (IDSign.RISCV64.hashImage p.link) (hashCallView p.layout (invoke p.link f .hash s)
      (invoke p.link f .hash s)) m
  plan : HashCall.Plan p.layout p.copy

structure DigestRun (p : LeafPlan f) (s t : CPU) (a : Config) (d : Fn) (tr : DigestTrace) : Prop where
  site : HashSite f s a d
  scalar : a.scalar = some d
  call : ∃ (r : DigestAccess p s) (v : RegisterMachine), HashCall.Return p.layout p.copy
    (IDSign.RISCV64.hashImage p.link) (invoke p.link f .hash s) r.plan r.m v t tr
  post : Hashed f t a d

theorem HashSite.digest_pair (h : HashSite f s a d) (k : HashSite f t b e)
    (ok : a.scalar = some d) (valid : b.scalar = some e)
    (left : DigestAccess p s) (right : DigestAccess p t) :
    ∃ u v tr, DigestRun p s u a d tr ∧ DigestRun p t v b e tr := by
  have first := h.loan left.base left.view left.grant
  have second := k.loan right.base right.view right.grant
  obtain ⟨m,n,u,v,tr,x,y⟩ := HashCall.pair first second left.plan right.plan
    (h.args (l := p.link)).2.2.2 (k.args (l := p.link)).2.2.2 (h.together k)
  exact ⟨u,v,tr,⟨h,ok,⟨left,m,x⟩,h.hashed p.space ok x⟩,
    ⟨k,valid,⟨right,n,y⟩,k.hashed p.space valid y⟩⟩

end Discv5.Init.RISCV64
