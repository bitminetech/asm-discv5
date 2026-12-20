import ImportedProofs.Secp256k1Sign.RecordSignNativeRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerLocalPath
  applyPeer_effects applyHistory applyHistory_system applyHistory_frame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u v : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

variable {sk : Vector UInt8 32} {r : CPU} {z : RegisterMachine}

open Discv5.IDSign.RISCV64 (hashImage Nested)

open Discv5.Hash.RISCV64 (wrapperStack wrapperFrame)
variable {n w : RegisterMachine} {xs : List RLPHeader.RISCV64.Access} {ys : List Copy.RISCV64.Access}

open Crypto.Baseline (BorrowScope Authority Region)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (borrowScope linkedText)
open Discv5.IDSign.RISCV64 (Loan)


variable {scope : BorrowScope}

open Crypto.HMACSHA256.RISCV64 (EntrySailText)
open Crypto.Secp256k1.Sign.RISCV64 (destination)

abbrev dispatchTick (l : LinkLayout) (tick : Nat) (xs : List RLPHeader.RISCV64.Access)
    (ys : List Copy.RISCV64.Access) (r : CPU) :=
  hashTick l tick xs ys + hashTicks (hashImage l) (digestCall l r)

theorem Enclosed.to_signer {final out events} {schedule : MemorySchedule scope.protected}
    (h : Enclosed layout p l state (workPtr initial) x sk initial entered plan tick s m n u t xs v w r ys)
    (data : StateInput initial.mem state x sk) (prior : Saved initial s)
    (start : Ready layout p l initial entered (digestCall l r) z)
    (hashed : HashRun layout p l state (workPtr initial) x r z plan (hashTick l tick xs ys) final out events)
    (boundary : SignBoundary layout p l state initial entered schedule)
    (grants : SignGrant state (workPtr initial) (linkedAddress l + relative l .sign) (signCall l out))
    (images : SignImages (linkedAddress l + relative l .sign) (signCall l out))
    (digest : EntrySailText ((linkedAddress l + relative l .sign) + destination .mac) (signCall l out))
    (immutable : ∀ q, linkedText (linkedAddress l + relative l .sign) q →
      (((signCall l out).mem.perm q).w && !((signCall l out).mem.perm q).x) = false)
    (rights : ScopedPermissions scope (signCall l out).mem) :
    ∃ child c, Dispatch layout p l .sign plan (dispatchTick l tick xs ys r) out (slice l 51 3) final child ∧
      AtSigner layout p l state initial entered x sk initial.mem out child c schedule := by
  have ready := hashed.ready start boundary.os boundary.room boundary.apart
  obtain ⟨c,issue,loan⟩ := hashed.launch ready.caller data h.kept boundary.room grants images boundary.held rights
  obtain ⟨child,path,atCall⟩ := issue.dispatch ready boundary.os plan (dispatchTick l tick xs ys r)
  exact ⟨child,c,path,issue,atCall,boundary,by rw [issue.call];exact images.live digest immutable,
    loan,h.saved_hash prior hashed⟩

end Discv5.RecordBuild.RISCV64
