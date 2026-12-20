import ImportedProofs.Secp256k1Sign.RecordDigestSpace
import ImportedProofs.Secp256k1Sign.RecordHashStorageARM64
import ImportedProofs.Secp256k1Sign.RecordStartStorageARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Discv5.IDSign.ARM64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 (CallWords CallTrace)
variable {s t : State} {copy sha keccak : Address} {calls : CallWords} {seen : CallTrace}
    {fast os} {c d : Nested fast os (target l base .sign)}

open Discv5.Copy.ARM64 (Observation)
variable {i u v : State} {xs : List RLPHeader.ARM64.Access} {ys : List Observation}

open Discv5.Hash.ARM64 (stackOwned digestAddress digestRegion)


open Crypto.HMACSHA256 (stackRegion)
open Crypto.Baseline (Region)

structure DigestPosition (l : LinkLayout) (base work : Address) (x : Input) (s : State) : Prop where
  fits : (payload x).length ≤ 233
  atPC : s.pc = target l base .digest
  top : s.sp = work
  src : s.readReg64 .x0 = work + 1408
  size : (s.readReg64 .x1).toNat = (content x).length
  dst : s.readReg64 .x2 = work + 1776
  select : s.readReg64 .x3 = 1
  link : s.readReg64 .lr = base + 0xac
  live : s.status = .Running

theorem Enclosed.digest_position {history trace}
    (h : Enclosed l base (statePtr i) (workPtr i) x sk i s t u xs ys)
    (prefixRun : PayloadRun l x sk i s trace history)
    (room : SignSpace (statePtr i) (workPtr i) 2032) :
    DigestPosition l base (workPtr i) x (digestCall l u) ∧
    RecordBuild.Stable (workPtr i) 2032 96 i.mem (digestCall l u).mem := by
  have steps := (prefixRun.storage room).trans (widen_local h.local_write room (by intro no;contradiction))
  obtain ⟨ip,back,top,_,_,src,len,dst,sel,mem,_⟩ := h.body.digest h.small
  have pc : u.pc = base + 0x90 := by rw [h.body.pc,h.body.start,BitVec.add_assoc];rfl
  have cursor : u.readReg64 .x0 = u.sp + 1408 + BitVec.ofNat 64 (content x).length := by
    rw [h.body.stack];exact h.body.result.next
  have live := (digest_args l pc cursor).2.2.1.trans h.body.transfer.live
  refine ⟨⟨h.small,ip,top,src,len,dst,sel,back,live⟩,?_⟩
  rw [mem];exact steps

theorem DigestPosition.inside (h : DigestPosition l base work x s)
    (room : SignSpace state work 2032) (q : Address)
    (hit : (stackOwned s).Contains q) :
    (stackRegion work 2032).Contains q := by
  rw [stackOwned,h.top] at hit
  exact room.slice_below (offset := 0) (len := 848) (by decide) _ hit

end Discv5.RecordBuild.ARM64
