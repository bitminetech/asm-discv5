import ImportedProofs.Secp256k1Sign.InitBadMappedARM64
import ImportedProofs.Secp256k1Sign.InitBadZeroARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

theorem apart {q : Address} (h : q.toNat < 917568 ∨ 919664 ≤ q.toNat) :
    ¬ Discv5.Zero.ARM64.Within (Discv5.Zero.ARM64.destination entered)
      (Discv5.Zero.ARM64.size entered) q := by
  rw [zero_ptr,zero_size]
  rintro ⟨i,hi,eq⟩
  subst q
  change (917568#64 + BitVec.ofNat 64 i).toNat < 917568 ∨
    919664 ≤ (917568#64 + BitVec.ofNat 64 i).toNat at h
  rw [location (by omega)] at h
  omega

theorem mounted {g : ZeroLoan plan .stage (startCPU cpu)} {u tr}
    (run : ZeroRun g 2096 u tr) :
    Mounted (invoke plan.link args .publicKey (atKey u)) := by
  have entry := g.entry launch.stage.sitePC
  have pos := ZeroRun.resume (r := g) run launch.stage.sitePC
  obtain ⟨key,mem,src,dst⟩ := At.key_call pos
  have safe := _root_.ARM64.discv5_zero.equal.memorySafety _ _ _ entry run.1
  refine ⟨rfl,key.live,key.stack,key.link (l := plan.link),src,dst,?_,?_⟩
  · intro q
    change (runDecoded keyArgs u).mem.perm q = _
    rw [mem]
    exact (safe.2.2 q).trans (entry_perm q)
  · intro q away
    change (runDecoded keyArgs u).mem.cells q = _
    rw [mem]
    exact (safe.2.1 q (apart (by omega))).trans (entry_cells (outside_save (by omega)))

end Discv5.Init.ARM64.Example
