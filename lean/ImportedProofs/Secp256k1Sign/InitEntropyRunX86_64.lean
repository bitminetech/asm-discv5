import ImportedProofs.Secp256k1Sign.InitSeedKeepX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3600000
attribute [local irreducible] reference nodeId

variable {s u v t w z : Cpu} {f : Frame} {p : LeafPlan f} {a b : Config} {d e : Fn}
    {label : SeedLabel} {tr : PointTrace}

structure EntropyTrace where
  hash : DigestTrace
  seed : SeedTrace

structure EntropyAccess (p : LeafPlan f) (label : SeedLabel) (u v : Cpu) (a : Config) (d : Fn) : Prop where
  stage : OutsideStage p f.config 152
  separate : ConfigSpace p u v
  hash : Nonempty (DigestAccess p (atHash v))
  seed : ∀ m xs, DigestRun p (atHash v) m a d xs →
    SeedSpace p label (atSeed m a) ∧ Nonempty (SeedAccess p label (atSeed m a))

structure EntropyRun (p : LeafPlan f) (label : SeedLabel) (v m n : Cpu) (a : Config) (d : Fn)
    (tr : EntropyTrace) : Prop where
  hash : DigestRun p (atHash v) m a d tr.hash
  seed : SeedRun p label (atSeed m a) n a d tr.seed
  ready : IdentitySite f (atIdentity n) a d
  data : Slice (byteView (atIdentity n).mem) f.config 152 a.byte

theorem PointRun.entropy_pair (h : PointRun p s u v a d tr) (k : PointRun p t w z b e tr)
    (left : EntropyAccess p label u v a d) (right : EntropyAccess p label w z b e) :
    ∃ m n r q ts, EntropyRun p label v m n a d ts ∧ EntropyRun p label z r q b e ts := by
  obtain ⟨lh⟩ := left.hash
  obtain ⟨rh⟩ := right.hash
  obtain ⟨m,r,xs,first,second⟩ := h.ready.digest_pair k.ready h.scalar k.scalar lh rh
  obtain ⟨spaceL,⟨ls⟩⟩ := left.seed _ _ first
  obtain ⟨spaceR,⟨rs⟩⟩ := right.seed _ _ second
  have siteL := h.seed first left.stage left.separate
  have siteR := k.seed second right.stage right.separate
  obtain ⟨n,q,ys,x,y⟩ := siteL.seed_pair siteR left.stage ls rs
  have dataL := h.seed_config first left.stage left.separate
  have dataR := k.seed_config second right.stage right.separate
  obtain ⟨idL,cfgL⟩ := x.identity spaceL dataL
  obtain ⟨idR,cfgR⟩ := y.identity spaceR dataR
  exact ⟨m,n,r,q,⟨xs,ys⟩,⟨first,x,idL,cfgL⟩,⟨second,y,idR,cfgR⟩⟩

end Discv5.Init.X86_64
