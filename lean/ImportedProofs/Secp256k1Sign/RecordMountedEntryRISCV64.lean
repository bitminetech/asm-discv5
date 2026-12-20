import ImportedProofs.Secp256k1Sign.RecordHashStorageRISCV64
import ImportedProofs.Secp256k1Sign.RecordStartStorageRISCV64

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

theorem retained_sail_text {base : Addr} {child : CPU}
    (text : SignText base initial) (kept : RecordBuild.Stable (workPtr initial) 2224 0 initial.mem child.mem)
    (off : ∀ q, linkedText base q → ¬storage (workPtr initial) 2224 0 q) :
    EntrySailText (base + destination .mac) child := by
  have octet (q : Addr) (hit : linkedText base q) : child.mem.read8 q = initial.mem.read8 q :=
    Crypto.ARM64.Imported.read8_of_cell _ (kept.outside _ (off q hit))
  refine ⟨?_,?_,(kept.exec _ _).trans text.digest.shaExec,
    fun r family => (kept.exec _ _).trans (text.digest.localExec r family),?_⟩
  · intro i hi
    exact (octet _ (.inl (.inl (caller_region_contains_offset
      (callerImage (shaAddress (base + destination .mac))) text.placement.shaFits i hi)))).trans
      (text.digest.shaLoaded i hi)
  · intro i hi
    simpa only [kept.perm] using text.digest.shaReadOnly i hi
  · intro r family j
    exact (octet _ (.inr (.inl ⟨r,family,r.image.size + j.val,by omega,rfl⟩))).trans
      (text.digest.suffix r family j)

theorem Enclosed.mounted {seqEntry seqTick history trace} {final out events} {schedule : MemorySchedule scope.protected}
    (h : Enclosed layout p l (statePtr initial) (workPtr initial) x sk initial entered plan tick s m n u t xs v w r ys)
    (data : StateInput initial.mem (statePtr initial) x sk)
    (prefixRun : PayloadRun layout p l x sk initial entered seqEntry plan seqTick s m trace history)
    (start : Ready layout p l initial entered (digestCall l r) z)
    (hashed : HashRun layout p l (statePtr initial) (workPtr initial) x r z plan (hashTick l tick xs ys) final out events)
    (boundary : SignBoundary layout p l (statePtr initial) initial entered schedule)
    (assets : Mounted (statePtr initial) (workPtr initial) (linkedAddress l + relative l .sign) initial)
    (text : SignText (linkedAddress l + relative l .sign) initial)
    (off : ∀ q, linkedText (linkedAddress l + relative l .sign) q → ¬storage (workPtr initial) 2224 0 q)
    (rights : ScopedPermissions scope initial.mem) :
    ∃ child c, Dispatch layout p l .sign plan (dispatchTick l tick xs ys r) out (slice l 51 3) final child ∧
      AtSigner layout p l (statePtr initial) initial entered x sk initial.mem out child c schedule := by
  have code := (hashed.ready start boundary.os boundary.room boundary.apart).caller
  have kept := (prefixRun.storage boundary.room).trans (h.sign_storage hashed boundary.room code)
  have pos := (hashed.sign_position code).1
  refine h.to_signer data prefixRun.outcome.2.1 start hashed boundary (assets.grants kept)
    (assets.images pos boundary.room kept) (retained_sail_text text kept off) ?_ (rights.preserved kept.perm)
  intro q hit
  rw [kept.perm]
  exact text.immutable q hit

end Discv5.RecordBuild.RISCV64
