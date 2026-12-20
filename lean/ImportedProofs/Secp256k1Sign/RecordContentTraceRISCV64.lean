import ImportedProofs.Secp256k1Sign.RecordToSignerRISCV64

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

theorem Enclosed.public {sk' initial' entered' plan' tick' s' m' n' u' t' xs' v' w' r' ys'}
    (one : Enclosed layout p l state work x sk initial entered plan tick s m n u t xs v w r ys)
    (two : Enclosed layout p l state work x sk' initial' entered' plan' tick' s' m' n' u' t' xs' v' w' r' ys') :
    xs = xs' ∧ ys = ys' :=
  ⟨one.header.public two.header, one.body.public two.body⟩

theorem Enclosed.hash_public {sk' initial' entered' plan' tick' s' m' n' u' t' xs' v' w' r' ys'}
    {final out events z' final' out' events'}
    (one : Enclosed layout p l state work x sk initial entered plan tick s m n u t xs v w r ys)
    (two : Enclosed layout p l state work x sk' initial' entered' plan' tick' s' m' n' u' t' xs' v' w' r' ys')
    (left : HashRun layout p l state work x r z plan (hashTick l tick xs ys) final out events)
    (right : HashRun layout p l state work x r' z' plan' (hashTick l tick' xs' ys') final' out' events') :
    xs = xs' ∧ ys = ys' ∧ events = events' :=
  ⟨(one.public two).1, (one.public two).2, left.public right⟩

end Discv5.RecordBuild.RISCV64
