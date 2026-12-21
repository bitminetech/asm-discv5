import ImportedProofs.Secp256k1Sign.InitKeyAccessARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Authority)
open Discv5.Imported
open Secp256k1Decompress.ARM64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

set_option maxRecDepth 40000
set_option maxHeartbeats 2800000

variable {s t : State} {f : Frame} {l : LinkLayout} {a b : Config} {d e : Fn} {p q : BorrowScope}

structure ExpandAccess (s : State) (p : BorrowScope) : Prop where
  entry : Entry s
  rights : ScopedPermissions p s.mem
  power : (readLimbs s.mem (s.pc + 0x1b48#64)).value = Secp256k1PointAffine.inverseExponent
  returnSite : ∀ r, (images s.pc r).fetch (s.readReg64 .lr) = none

theorem ExpandSite.pair (h : ExpandSite f s a d) (k : ExpandSite f t b e)
    (space : Space f) (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some e)
    (left : ExpandAccess (invoke l f .decompress s) p)
    (right : ExpandAccess (invoke l f .decompress t) q) :
    ∃ tr u v, Expand.Return (invoke l f .decompress s) u d p tr ∧
      Expand.Return (invoke l f .decompress t) v e q tr ∧
      HashSite f (runDecoded hashArgs u) a d ∧ HashSite f (runDecoded hashArgs v) b e := by
  obtain ⟨tr,u,v,x,y⟩ := Expand.pair
    ⟨h.key,left.entry,left.rights,left.power,left.returnSite⟩
    ⟨k.key,right.entry,right.rights,right.power,right.returnSite⟩
    pub ok valid (h.together k)
  exact ⟨tr,u,v,x,y,h.expanded space x,k.expanded space y⟩

end Discv5.Init.ARM64
