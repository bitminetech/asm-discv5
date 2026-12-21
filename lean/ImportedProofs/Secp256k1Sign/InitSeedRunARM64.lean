import ImportedProofs.Secp256k1Sign.InitDigestKeepARM64
import ImportedProofs.Secp256k1Sign.InitSeedEntryARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 44000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

abbrev SeedLabel := BitVec 32
abbrev SeedTrace := List InstructionObservation

variable {f : Frame} {p : LeafPlan f} {s t u v : State} {a b : Config} {d e : Fn}
    {label : SeedLabel} {tr : PointTrace} {ts : DigestTrace}

theorem PointRun.seed_config (h : PointRun p s u v a d tr)
    (hash : DigestRun p (atHash v) t a d ts)
    (off : OutsideStage p f.config 152) (space : ConfigSpace p u v)
    (access : Access t.mem f.config f.stage) :
    Slice (atSeed t a).mem f.config 152 a.byte := by
  have input := h.ready_limits hash off space
  obtain ⟨_,_,_,keep,_⟩ := hash.post.pos.reseed_call input hash.post.data access
  rw [atSeed,keep]
  exact input.afterFlag.config

structure SeedAccess (p : LeafPlan f) (label : SeedLabel) (s : State) : Prop where
  grant : InitEntry (f.target p.link .reseed) (digestLink p.link f).sha label (invoke p.link f .reseed s)

structure SeedRun (p : LeafPlan f) (label : SeedLabel) (s t : State) (a : Config) (d : Fn)
    (tr : SeedTrace) : Prop where
  site : SeedSite f s a d
  call : ∃ _r : SeedAccess p label s, Reseeding.Return (f.target p.link .reseed) (digestLink p.link f).sha label
    (invoke p.link f .reseed s) t a tr

theorem SeedSite.seed_pair (h : SeedSite f s a d) (k : SeedSite f t b e)
    (left : SeedAccess p label s) (right : SeedAccess p label t) :
    ∃ u v tr, SeedRun p label s u a d tr ∧ SeedRun p label t v b e tr := by
  have first := h.loan p.space p.aligned left.grant
  have second := k.loan p.space p.aligned right.grant
  obtain ⟨tr,u,v,x,y⟩ := Reseeding.pair first second
    (h.payload) (k.payload) (h.together k)
  exact ⟨u,v,tr,⟨h,⟨left,x⟩⟩,⟨k,⟨right,y⟩⟩⟩

end Discv5.Init.ARM64
