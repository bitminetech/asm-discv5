import ImportedProofs.Secp256k1Sign.InitKeyAccessRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (BorrowScope Authority)
open Discv5.Imported
open Secp256k1Decompress.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 40000
set_option maxHeartbeats 2800000

variable {s t : CPU} {f : Frame} {l : LinkLayout} {a b : Config} {d e : Fn}

structure ExpandAccess (s : CPU) : Prop where
  entry : CallableEntry s

theorem ExpandSite.pair (h : ExpandSite f s a d) (k : ExpandSite f t b e)
    (space : Space f) (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some e)
    (left : ExpandAccess (invoke l f .decompress s))
    (right : ExpandAccess (invoke l f .decompress t)) :
    ∃ tr u v, Expand.Return (invoke l f .decompress s) u d tr ∧
      Expand.Return (invoke l f .decompress t) v e tr ∧
      HashSite f (evalArgs hashArgs u) a d ∧ HashSite f (evalArgs hashArgs v) b e := by
  obtain ⟨tr,u,v,x,y⟩ := Expand.pair
    ⟨h.key,left.entry⟩
    ⟨k.key,right.entry⟩
    pub ok valid (h.together k)
  exact ⟨tr,u,v,x,y,h.expanded space x,k.expanded space y⟩

end Discv5.Init.RISCV64
