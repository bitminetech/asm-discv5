import ImportedProofs.Secp256k1Sign.RecordRunBoundX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.Secp256k1.Sign.X86_64 (borrowScope)
open Crypto.HMACSHA256 (regionSlice_inside)

def footprint (state work q : Address) : Prop :=
  storage work 1992 56 q ∨ Copy.ARM64.Within (state + 184) 308 q

theorem SignPosition.writes {state work : Address} {signer : Cpu} (h : SignPosition state work signer)
    (room : SignSpace state work 1992) (base q : Address)
    (write : (borrowScope false .linux base signer).exclusive q) : storage work 1992 56 q := by
  rcases write with scratch | out
  · rw [h.private_window] at scratch
    exact .inl (regionSlice_inside _ 0 1984 room.valid
      (by change 0 + 1984 ≤ 1992;decide) q scratch)
  · rw [h.output_eq] at out
    obtain ⟨j,hj,rfl⟩ := contains_offset (room.result_inside q out)
    exact .inr ⟨j,by omega,rfl⟩

theorem record_footprint {state work : Address} (room : SignSpace state work 1992)
    (q : Address) (write : changes state work true q) : footprint state work q := by
  rcases write with (⟨j,hj,rfl⟩ | ⟨yes,j,hj,rfl⟩) | hit
  · exact .inl (.inr ⟨j,by omega,rfl⟩)
  · left
    apply storage_slice room 8 (by decide)
    rw [show BitVec.ofNat 64 8 = (8 : Address) from rfl]
    bv_omega
  · exact .inr hit

end Discv5.RecordBuild.X86_64
