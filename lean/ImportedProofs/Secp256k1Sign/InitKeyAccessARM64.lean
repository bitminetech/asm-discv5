import ImportedProofs.Secp256k1Sign.InitHashSiteARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Discv5.Imported.Secp256k1PublicKey.ARM64
open Crypto.ARM64.Linked

set_option maxRecDepth 40000
set_option maxHeartbeats 2600000

variable {s t : State} {f : Frame} {l : LinkLayout} {a b : Config}

structure KeyAccess (l : LinkLayout) (f : Frame) (s : State) : Prop where
  ready : let p := f.target l .publicKey
          let u := invoke l f .publicKey s
          CallerResources p (cpuCallScope p u) ⟨KeyCall.child p u,0⟩

theorem KeySite.loan (h : KeySite f s) (data : Slice s.mem f.config 152 a.byte)
    (r : KeyAccess l f s) : KeyCall.Entry (f.target l .publicKey) (invoke l f .publicKey s) a :=
  ⟨rfl,h.bytes data,r.ready⟩

theorem KeySite.pair (h : KeySite f s) (k : KeySite f t) (space : Space f)
    (data : Slice s.mem f.config 152 a.byte) (other : Slice t.mem f.config 152 b.byte)
    (left : KeyAccess l f s) (right : KeyAccess l f t) (pub : Public a b) :
    ∃ tr u v,
      KeyCall.Return (f.target l .publicKey) (invoke l f .publicKey s) u a tr ∧
      KeyCall.Return (f.target l .publicKey) (invoke l f .publicKey t) v b tr ∧
      Keyed f u a ∧ Keyed f v b ∧ tr.length ≤ KeyCall.budget := by
  obtain ⟨tr,u,v,x,y,size⟩ := KeyCall.pair (h.loan data left) (k.loan other right) pub
    (h.together k)
  exact ⟨tr,u,v,x,y,h.returned space.low space.high x,
    k.returned space.low space.high y,size⟩

end Discv5.Init.ARM64
