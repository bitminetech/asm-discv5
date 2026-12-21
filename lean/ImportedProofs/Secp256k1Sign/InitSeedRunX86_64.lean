import ImportedProofs.Secp256k1Sign.InitDigestKeepX86_64
import ImportedProofs.Secp256k1Sign.InitSeedEntryX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Reseed.X86_64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 44000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

abbrev SeedLabel := UInt32
abbrev SeedTrace := Reseeding.Trace

variable {f : Frame} {p : LeafPlan f} {s t u v : Cpu} {a b : Config} {d e : Fn}
    {label : SeedLabel} {tr : PointTrace} {ts : DigestTrace}

theorem PointRun.seed_config (h : PointRun p s u v a d tr)
    (hash : DigestRun p (atHash v) t a d ts)
    (off : OutsideStage p f.config 152) (space : ConfigSpace p u v) :
    Slice (byteView (atSeed t a).mem) f.config 152 a.byte := by
  have input := h.ready_limits hash off space
  obtain ⟨_,_,_,keep,_⟩ := hash.post.pos.reseed_call input hash.post.data
  rw [atSeed,keep]
  exact config_after_short input

structure SeedAccess (p : LeafPlan f) (label : SeedLabel) (s : Cpu) where
  auth : Crypto.Baseline.Authority
  grant : InitEntry (f.target p.link .reseed) (digestLink p.link f).sha label (invoke p.link f .reseed s) auth

structure SeedRun (p : LeafPlan f) (label : SeedLabel) (s t : Cpu) (a : Config) (d : Fn)
    (tr : SeedTrace) : Prop where
  site : SeedSite f s a d
  call : ∃ r : SeedAccess p label s, Reseeding.Return (f.target p.link .reseed) (digestLink p.link f).sha label
    (invoke p.link f .reseed s) t r.auth a tr

theorem SeedSite.seed_pair (h : SeedSite f s a d) (k : SeedSite f t b e)
    (off : OutsideStage p f.config 152)
    (left : SeedAccess p label s) (right : SeedAccess p label t) :
    ∃ u v tr, SeedRun p label s u a d tr ∧ SeedRun p label t v b e tr := by
  have first := h.loan p.space p.aligned left.grant
  have second := k.loan p.space p.aligned right.grant
  obtain ⟨tr,u,v,x,y⟩ := Reseeding.pair first second
    (h.payload p.space off.link) (k.payload p.space off.link) (h.together k)
  exact ⟨u,v,tr,⟨h,⟨left,x⟩⟩,⟨k,⟨right,y⟩⟩⟩

end Discv5.Init.X86_64
