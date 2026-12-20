import ImportedProofs.Secp256k1Sign.RecordDigestSpace
import ImportedProofs.Secp256k1Sign.RecordHashStorageX86_64
import ImportedProofs.Secp256k1Sign.RecordStartStorageX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open Discv5.IDSign.X86_64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open X86
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute)
variable {s t : Cpu} {a : Crypto.Baseline.Authority} {sha keccak : Address} {sh kw : UInt32} {seen : List Event}
    {fast os} {c d : Nested fast os (base + BitVec.ofInt 64 (targetOffset l .sign))}

open Discv5.Copy.X86_64 (Observation Grants)
variable {i u v : Cpu} {xs : List RLPHeader.X86_64.Access} {ys : List Observation}
    {aH : RLPHeader.X86_64.Authority} {g : Grants}

open Discv5.Hash.X86_64 (writableStack)


open Crypto.HMACSHA256 (stackRegion)
open Crypto.Baseline (Region)
theorem caller_slot (space : SignSpace state work 1992) : ReturnSpace state work work := by
  constructor
  · intro i hi j hj eq
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset
      (⟨state,2096⟩ : Region) space.stateValid i hi
    apply space.distinct _ ⟨?_,hit⟩
    rw [eq]
    exact space.slice_below (offset := 0) (len := 8) (by decide) _
      (Crypto.ARM64.Imported.caller_region_contains_offset _
        (Crypto.HMACSHA256.stackRegion_valid work 8 (by have := space.available;omega)) j hj)
  · intro i hi j hj eq
    bv_omega

structure DigestPosition (l : LinkLayout) (base work : Address) (x : Input) (s : Cpu) : Prop where
  fits : (payload x).length ≤ 233
  atPC : s.rip = hashPC l base
  top : s.regs.rsp = work - 8
  src : s.regs.rdi = work + 1408
  size : s.regs.rsi.toNat = (content x).length
  dst : s.regs.rdx = work + 1776
  select : s.regs.rcx = 1
  link : s.mem.readSize .q (s.regs.get .rsp) = base + 187
  live : s.ms = none
  forward : s.flags.df = false

theorem Enclosed.digest_position {history trace} {au ab}
    (h : Enclosed aH g l base (statePtr i) (workPtr i) x sk i s t u xs ys)
    (prefixRun : PayloadRun au ab l x sk i s trace history)
    (room : SignSpace (statePtr i) (workPtr i) 1992) :
    DigestPosition l base (workPtr i) x (digestCall l base u) ∧
    RecordBuild.Stable (workPtr i) 1992 56 (byteView i.mem) (byteView (digestCall l base u).mem) := by
  have steps := (prefixRun.storage room).trans (widen_local h.local_write room (by intro;decide))
  obtain ⟨_,ip,top,_,_,src,len,dst,sel,_⟩ := h.body.digest h.small
    (by rw [h.body.stack];exact caller_slot room)
  have cursor : u.regs.rax = u.regs.rsp + 1408 + BitVec.ofNat 64 (content x).length := by
    rw [h.body.stack];exact h.body.result.next
  obtain ⟨_,live,mem,sp,_,_,_,df,_⟩ := digest_args h.body.transfer.live cursor
  have direction : u.flags.df = false :=
    (congrArg (fun t : Cpu => t.flags.df) h.body.transfer.frame).trans h.body.transfer.admitted.dfClear
  refine ⟨⟨h.small,ip,top,src,len,dst,sel,hash_link l base u,live,df.trans direction⟩,?_⟩
  apply steps.trans
  apply widen_local (link := true) _ room (by intro;decide)
  change LocalWrite _ _ _ (byteView ((execute digestArgs u).mem.writeSize .q
    ((execute digestArgs u).regs.rsp - 8#64) _))
  rw [mem,sp,h.body.stack]
  exact return_write _ _ _

theorem DigestPosition.inside (h : DigestPosition l base work x s)
    (room : SignSpace state work 1992) (q : Address)
    (hit : (writableStack s).Contains q) :
    (stackRegion work 1992).Contains q := by
  have addr : s.regs.get .rsp - 904#64 = work - BitVec.ofNat 64 (8+904) := by
    change s.regs.rsp - 904#64 = _
    rw [h.top];bv_omega
  rw [writableStack,addr] at hit
  exact room.slice_below (offset := 8) (len := 904) (by decide) _ hit

end Discv5.RecordBuild.X86_64
