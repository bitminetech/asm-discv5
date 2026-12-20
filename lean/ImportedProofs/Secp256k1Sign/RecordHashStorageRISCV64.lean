import ImportedProofs.Secp256k1Sign.RecordSignConnectRISCV64
import ImportedProofs.Secp256k1Sign.RecordMountedRISCV64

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

theorem Enclosed.sign_storage {final out events} (h : Enclosed layout p l state (workPtr initial) x sk initial entered plan tick s m n u t xs v w r ys)
    (hashed : HashRun layout p l state (workPtr initial) x r z plan (hashTick l tick xs ys) final out events)
    (room : SignSpace state (workPtr initial) 2224) (code : CallerCode l out) :
    RecordBuild.Stable (workPtr initial) 2224 0 s.mem (signCall l out).mem := by
  have first : RecordBuild.Stable (workPtr initial) 2224 0 s.mem r.mem :=
    widen_local h.local_write room (by intro no;contradiction)
  apply first.trans
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mem,_⟩ := h.body.digest h.after.caller h.small
  rw [(hashed.sign_position code).2.2.2,← mem]
  refine ⟨?_,fun q => (hashed.perms q).symm,hashed.readable⟩
  intro q outside
  have away : ¬workspace (workPtr initial) false q := by
    rintro (⟨j,hj,eq⟩ | ⟨no,_⟩)
    · exact outside (.inr ⟨j,by omega,eq⟩)
    · contradiction
  apply hashed.outside q
  refine ⟨?_,by rw [hashed.dst];exact skip_digest away⟩
  have sp : (digestCall l r).reg 2 = workPtr initial - 112 := by
    have top := hashed.top
    bv_omega
  unfold scratch wrapperStack wrapperFrame
  rw [sp]
  rintro (hit | hit)
  · obtain ⟨j,hj,rfl⟩ := contains_offset hit
    apply outside
    apply storage_slice room 560 (by decide)
    bv_omega
  · obtain ⟨j,hj,rfl⟩ := contains_offset hit
    apply outside
    apply storage_slice room 992 (by decide)
    bv_omega

end Discv5.RecordBuild.RISCV64
