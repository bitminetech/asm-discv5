import ImportedProofs.Secp256k1Sign.RecordDigestSpace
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


open Crypto.HMACSHA256 (stackRegion)
open Crypto.Baseline (Region Address)

structure DigestPosition (l : LinkLayout) (work : Address) (x : Input) (s : CPU) : Prop where
  fits : (payload x).length ≤ 233
  atPC : s.pc = Hash.RISCV64.wrappedAddress (hashImage l)
  top : s.reg 2 = work - 112
  src : s.reg 10 = work + 1408
  size : (s.reg 11).toNat = (content x).length
  dst : s.reg 12 = work + 1776
  select : s.reg 13 = 1
  link : s.reg 1 = linkedAddress l + 0x9c

theorem Enclosed.digest_position {seqEntry seqTick history trace}
    (h : Enclosed layout p l (statePtr initial) (workPtr initial) x sk initial entered plan tick s m n u t xs v w r ys)
    (prefixRun : PayloadRun layout p l x sk initial entered seqEntry plan seqTick s m trace history)
    (room : SignSpace (statePtr initial) (workPtr initial) 2224) :
    DigestPosition l (workPtr initial) x (digestCall l r) ∧
    RecordBuild.Stable (workPtr initial) 2224 0 initial.mem (digestCall l r).mem := by
  have steps := (prefixRun.storage room).trans (widen_local h.local_write room (by intro no;contradiction))
  obtain ⟨_,_,pc,back,top,_,_,src,len,dst,sel,mem,_⟩ := h.body.digest h.after.caller h.small
  have stack := h.body.top
  refine ⟨⟨h.small,pc.trans (hash_target l),by rw [top,← stack];bv_omega,src,len,dst,sel,back⟩,?_⟩
  rw [mem];exact steps

theorem DigestPosition.inside (h : DigestPosition l work x s)
    (room : SignSpace state work 2224) (q : Address)
    (hit : scratch s q) :
    (stackRegion work 2224).Contains q := by
  unfold scratch wrapperStack wrapperFrame at hit
  rw [h.top] at hit
  rcases hit with first | second
  · have addr : work - 112 - 448#64 = work - BitVec.ofNat 64 (112 + 448) := by bv_omega
    rw [addr] at first
    exact room.slice_below (offset := 112) (len := 448) (by decide) _ first
  · have addr : work - 112 - 448#64 + 0xfffffffffffffe50#64 =
        work - BitVec.ofNat 64 (560 + 432) := by bv_omega
    rw [addr] at second
    exact room.slice_below (offset := 560) (len := 432) (by decide) _ second

end Discv5.RecordBuild.RISCV64
