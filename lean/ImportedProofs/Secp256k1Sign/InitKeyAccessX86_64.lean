import ImportedProofs.Secp256k1Sign.InitHashSiteX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (BorrowScope)
open Discv5.Imported.Secp256k1PublicKey.X86_64

set_option maxRecDepth 40000
set_option maxHeartbeats 2600000

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {a b : Config}

structure KeyAccess (l : LinkLayout) (f : Frame) (s : Cpu) where
  scope : BorrowScope
  authority : Crypto.Baseline.Authority
  ready : CallResources (f.target l .publicKey) authority scope (invoke l f .publicKey s)
  env : Crypto.X86_64.Environment scope
  tick : Nat
  config : OffLink f f.config 32
  kept : ∀ i < 2096, 65 ≤ i →
    let q := f.stage + BitVec.ofNat 64 i
    scope.protected q ∧ ¬authority.writable q

def KeySite.loan (h : KeySite f s) (data : Slice (byteView s.mem) f.config 152 a.byte)
    (r : KeyAccess l f s) : KeyCall.Entry (f.target l .publicKey) (invoke l f .publicKey s) a r.scope :=
  ⟨r.authority,r.ready,h.bytes data r.config⟩

theorem KeySite.pair (h : KeySite f s) (k : KeySite f t) (space : Space f)
    (data : Slice (byteView s.mem) f.config 152 a.byte) (other : Slice (byteView t.mem) f.config 152 b.byte)
    (left : KeyAccess l f s) (right : KeyAccess l f t) (pub : Public a b) :
    ∃ tr u v,
      KeyCall.Return (h.loan data left) left.env left.tick u tr ∧
      KeyCall.Return (k.loan other right) right.env right.tick v tr ∧
      Keyed f u a ∧ Keyed f v b ∧ tr.length ≤ KeyCall.budget := by
  obtain ⟨tr,u,v,x,y,size⟩ := KeyCall.pair (h.loan data left) (k.loan other right) pub
    (h.together k) left.env right.env left.tick right.tick
  exact ⟨tr,u,v,x,y,h.returned space.stage left.kept x,
    k.returned space.stage right.kept y,size⟩

end Discv5.Init.X86_64
