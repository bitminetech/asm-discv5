import ImportedProofs.Secp256k1Sign.InitKeyAccessX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (BorrowScope Authority)
open Discv5.Imported
open Crypto.Secp256k1.Decompress.X86_64 (Invocation)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

set_option maxRecDepth 40000
set_option maxHeartbeats 2800000

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {a b : Config} {d e : Fn} {p q : Authority}

structure ExpandAccess (s : Cpu) (p : Authority) : Prop where
  entry : Invocation s.rip p s
  rights : ScopedAuthority (Expand.scope s) p
  outside : Expand.Outside s

theorem ExpandSite.pair (h : ExpandSite f s a d) (k : ExpandSite f t b e)
    (space : Space f) (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some e)
    (left : ExpandAccess (invoke l f .decompress s) p)
    (right : ExpandAccess (invoke l f .decompress t) q) :
    ∃ tr u v, Expand.Return (invoke l f .decompress s) u d p tr ∧
      Expand.Return (invoke l f .decompress t) v e q tr ∧
      HashSite f (execute hashArgs u) a d ∧ HashSite f (execute hashArgs v) b e := by
  obtain ⟨tr,u,v,x,y⟩ := Expand.pair
    ⟨h.key space,left.entry,left.rights,left.outside⟩
    ⟨k.key space,right.entry,right.rights,right.outside⟩
    pub ok valid (h.together k)
  exact ⟨tr,u,v,x,y,h.expanded space x,k.expanded space y⟩

end Discv5.Init.X86_64
