import ImportedProofs.Secp256k1Sign.InitHashSiteRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (BorrowScope)
open Discv5.Imported.Secp256k1PublicKey.RISCV64

set_option maxRecDepth 40000
set_option maxHeartbeats 2600000

variable {s t : CPU} {f : Frame} {l : LinkLayout} {a b : Config}

structure KeyAccess (l : LinkLayout) (f : Frame) (s : CPU) where
  policy : CPU → BorrowScope
  key : CallIn (f.target l .publicKey) policy
  entered : key.cpu = invoke l f .publicKey s
  env : Environment key

theorem KeySite.loan (h : KeySite f s) (data : Slice s.mem f.config 152 a.byte)
    (r : KeyAccess l f s) : KeyCall.Input r.key a := by
  unfold KeyCall.Input
  rw [r.entered]
  exact h.bytes data

theorem KeySite.pair (h : KeySite f s) (k : KeySite f t) (space : Space f)
    (data : Slice s.mem f.config 152 a.byte) (other : Slice t.mem f.config 152 b.byte)
    (left : KeyAccess l f s) (right : KeyAccess l f t) (pub : Public a b) :
    ∃ tr u v,
      KeyCall.Return left.key left.env a u tr ∧
      KeyCall.Return right.key right.env b v tr ∧
      Keyed f u.1 a ∧ Keyed f v.1 b := by
  have cpu : PublicEntry left.key.cpu right.key.cpu := by
    rw [left.entered,right.entered]
    exact h.together k
  obtain ⟨tr,u,v,x,y⟩ := KeyCall.pair (h.loan data left) (k.loan other right) pub
    cpu left.env right.env
  exact ⟨tr,u,v,x,y,h.returned space.low space.high left.entered x,
    k.returned space.low space.high right.entered y⟩

end Discv5.Init.RISCV64
