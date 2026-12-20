import ImportedProofs.Secp256k1Sign.RecordMountedEntryRISCV64
import ImportedProofs.Secp256k1Sign.RecordDigestAssetsRISCV64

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


open Discv5.IDSign.RISCV64 (SignText)
open Crypto.HMACSHA256.RISCV64 (shaAddress)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem Enclosed.reach {seqEntry seqTick history trace} {authority : Authority} {schedule : MemorySchedule scope.protected}
    (h : Enclosed layout p l (statePtr initial) (workPtr initial) x sk initial entered plan tick s m n u t xs v w r ys)
    (data : StateInput initial.mem (statePtr initial) x sk)
    (prefixRun : PayloadRun layout p l x sk initial entered seqEntry plan seqTick s m trace history)
    (boundary : SignBoundary layout p l (statePtr initial) initial entered schedule)
    (images : DigestAssets layout p l (workPtr initial) x initial entered authority)
    (observed : ObservedWork layout (workPtr initial))
    (assets : Mounted (statePtr initial) (workPtr initial) (linkedAddress l + relative l .sign) initial)
    (text : SignText (linkedAddress l + relative l .sign) initial)
    (off : ∀ q, linkedText (linkedAddress l + relative l .sign) q → ¬storage (workPtr initial) 2224 0 q)
    (rights : ScopedPermissions scope initial.mem) :
    ∃ z final out events, Dispatch layout p l .digest plan (digestTick l tick xs ys) r (slice l 45 5)
      (resumeAt plan (appendTick l tick xs) ys w) z ∧ Ready layout p l initial entered (digestCall l r) z ∧
      HashRun layout p l (statePtr initial) (workPtr initial) x r z plan (hashTick l tick xs ys) final out events ∧
    ∃ child c, Dispatch layout p l .sign plan (dispatchTick l tick xs ys r) out (slice l 51 3) final child ∧
      AtSigner layout p l (statePtr initial) initial entered x sk initial.mem out child c schedule := by
  obtain ⟨pos,kept⟩ := h.digest_position prefixRun boundary.room
  have space := boundary.room.hash_space (pos.inside boundary.room)
  obtain ⟨z,final,out,events,dispatch,start,hashed⟩ := h.digest boundary.os space
    (fun _ ready => pos.entry boundary.room assets.grant images kept ready boundary.os observed)
  exact ⟨z,final,out,events,dispatch,start,hashed,
    h.mounted data prefixRun start hashed boundary assets text off rights⟩

end Discv5.RecordBuild.RISCV64
