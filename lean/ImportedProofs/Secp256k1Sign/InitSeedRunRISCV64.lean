import ImportedProofs.Secp256k1Sign.InitDigestKeepRISCV64
import ImportedProofs.Secp256k1Sign.InitSeedEntryRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Reseed.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 44000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

abbrev SeedLabel := Addr → Prop
abbrev SeedTrace := ReseedObservation

variable {f : Frame} {p : LeafPlan f} {s t u v : CPU} {a b : Config} {d e : Fn}
    {label : SeedLabel} {tr : PointTrace} {ts : DigestTrace}

theorem PointRun.seed_config (h : PointRun p s u v a d tr)
    (hash : DigestRun p (atHash v) t a d ts)
    (off : OutsideStage p f.config 152) (space : ConfigSpace p u v) :
    Slice (atSeed t a).mem f.config 152 a.byte := by
  have input := h.ready_limits hash off space
  obtain ⟨_,_,_,keep,_⟩ := hash.post.pos.reseed_call input hash.post.data
  rw [atSeed,keep]
  exact input.afterFlag.config

structure SeedAccess (p : LeafPlan f) (label : SeedLabel) (s : CPU) where
  m : RegisterMachine
  view : VirtualState p.layout m (invoke p.link f .reseed s)
  grant : InitReseedEntry p.layout p.copy (reseedImage p.link) (f.target p.link .reseed) (invoke p.link f .reseed s) m
  peers : ReseedPeerEntry p.layout label p.copy (reseedImage p.link) (f.target p.link .reseed) (invoke p.link f .reseed s) m
  footprint : SeedFootprint p.layout (invoke p.link f .reseed s)
  plan : ReseedSchedule p.layout label

structure SeedRun (p : LeafPlan f) (label : SeedLabel) (s t : CPU) (a : Config) (d : Fn)
    (tr : SeedTrace) : Prop where
  site : SeedSite f s a d
  call : ∃ r : SeedAccess p label s, ∃ last, Reseeding.Return p.layout label p.copy (reseedImage p.link) (f.target p.link .reseed)
    (invoke p.link f .reseed s) r.m a r.plan tr t last

theorem SeedSite.seed_pair (h : SeedSite f s a d) (k : SeedSite f t b e)
    (left : SeedAccess p label s) (right : SeedAccess p label t) :
    ∃ u v tr, SeedRun p label s u a d tr ∧ SeedRun p label t v b e tr := by
  have first := h.loan left.view left.grant left.peers left.footprint
  have second := k.loan right.view right.grant right.peers right.footprint
  obtain ⟨tr,u,v,m,n,x,y⟩ := Reseeding.pair first second
    (h.payload) (k.payload) (h.together k) left.plan right.plan
  exact ⟨u,v,tr,⟨h,⟨left,m,x⟩⟩,⟨k,⟨right,n,y⟩⟩⟩

end Discv5.Init.RISCV64
