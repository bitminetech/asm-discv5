import ImportedProofs.Secp256k1Sign.RecordRunBoundARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.Secp256k1.Sign.ARM64 (borrowScope)
open Crypto.HMACSHA256 (regionSlice_inside)

def footprint (state work q : Address) : Prop :=
  storage work 2032 96 q ∨ Copy.ARM64.Within (state + 184) 308 q

theorem SignPosition.writes {state work : Address} {signer : State} (h : SignPosition state work signer)
    (room : SignSpace state work 2032) (base q : Address)
    (write : (borrowScope false .linux base signer).exclusive q) : storage work 2032 96 q := by
  rcases write with scratch | out
  · rw [h.private_window] at scratch
    exact .inl (regionSlice_inside _ 0 2032 room.valid
      (by change 0 + 2032 ≤ 2032;decide) q scratch)
  · rw [h.output_eq] at out
    obtain ⟨j,hj,rfl⟩ := contains_offset (room.result_inside q out)
    exact .inr ⟨j,by omega,rfl⟩

theorem record_footprint {state work : Address} (_room : SignSpace state work 2032)
    (q : Address) (write : changes state work false q) : footprint state work q := by
  rcases write with (⟨j,hj,rfl⟩ | ⟨yes,j,hj,rfl⟩) | hit
  · exact .inl (.inr ⟨j,by omega,rfl⟩)
  · exact (Bool.false_ne_true yes).elim
  · exact .inr hit

end Discv5.RecordBuild.ARM64
