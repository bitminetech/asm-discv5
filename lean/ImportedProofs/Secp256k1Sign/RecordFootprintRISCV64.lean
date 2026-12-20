import ImportedProofs.Secp256k1Sign.RecordRunBoundRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (linkedText)
open Discv5.IDSign.RISCV64 (Nested SignText)
attribute [local irreducible] reference signature wire


open Crypto.Secp256k1.Sign.RISCV64 (borrowScope)
open Crypto.HMACSHA256 (regionSlice_inside)
open Discv5.Baseline (Address)

def footprint (state work q : Address) : Prop :=
  storage work 2224 0 q ∨ Copy.ARM64.Within (state + 184) 308 q

theorem SignPosition.writes {signer : CPU} (h : SignPosition state work signer)
    (room : SignSpace state work 2224) (base q : Address)
    (write : (borrowScope base signer).exclusive q) : storage work 2224 0 q := by
  rcases write with scratch | out
  · rw [h.private_window] at scratch
    exact .inl (regionSlice_inside _ 0 2112 room.valid
      (by change 0 + 2112 ≤ 2224;decide) q scratch)
  · rw [h.output_eq] at out
    obtain ⟨j,hj,rfl⟩ := contains_offset (room.result_inside q out)
    exact .inr ⟨j,by omega,rfl⟩

theorem record_footprint (_room : SignSpace state work 2224)
    (q : Address) (write : changes state work false q) : footprint state work q := by
  rcases write with (⟨j,hj,rfl⟩ | ⟨yes,j,hj,rfl⟩) | hit
  · exact .inl (.inr ⟨j,by omega,rfl⟩)
  · exact (Bool.false_ne_true yes).elim
  · exact .inr hit

end Discv5.RecordBuild.RISCV64
