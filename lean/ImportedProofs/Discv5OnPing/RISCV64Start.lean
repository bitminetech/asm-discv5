import ImportedProofs.Discv5OnPing.Source
import Proofs.Discv5OnPingRISCV64Branch
import Proofs.Discv5OnPingRISCV64Scalar
import Proofs.Discv5OnPingRISCV64Bytes
import ImportedProofs.Discv5OnPing.Incoming
import ImportedProofs.Discv5OnPing.Keep
import Equal.Discv5MsgFieldRISCV64
import Equal.Discv5ItemUIntRISCV64
import Equal.Discv5RLPUIntRISCV64
import Equal.Discv5RLPBytesRISCV64
import Equal.Discv5ReplyRISCV64
import Equal.Discv5ReqidOutRISCV64

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

structure Links : Prop where
  field : Equal Discv5.Requirements.MsgField.RISCV64.requirements
  uint : Equal ItemUInt.RISCV64.requirements
  scalar : Equal RLPUInt.RISCV64.requirements
  bytes : Equal RLPBytes.RISCV64.requirements
  finish : Equal ReqidOut.RISCV64.requirements
  send : Equal Reply.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_msg_field.equal,RISCV64.discv5_item_uint.equal,RISCV64.discv5_rlp_uint.equal,
    RISCV64.discv5_rlp_bytes.equal,RISCV64.discv5_reqid_out.equal,RISCV64.discv5_reply.equal,
    fun _ h => every_call_site_exact h⟩

def first (p : Placement) (base : Address) (initial : Machine) (l : Layout) :=
  fieldCall (pushState p initial base 13) base l.scratch.base

def startTrace (base : Address) (initial : Machine) :=
  (observed initial base (siteAt 0) :: spillTrace initial base 13) ++ fieldEvents base

structure Start (p : Placement) (base : Address) (l : Layout) (i : Input) (r : Request)
    (code : Address → Prop) (initial : Machine) : Prop where
  space : Space l i r code
  entry : SaveEntry p initial base
  arch : l.isa = .riscv64
  sp : (stack initial).base = level l
  work : initial.regs.get? .x10 = some l.scratch.base
  input : Reply.Before (ramView p initial) l i
  parsed : Parsed (ramView p initial) l r
  source : Source (ramView p initial) l r
  image : ∀ a, (callerCode base).Contains a → code a
  distinct : Reply.RISCV64.Unique p l (loan l code)
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
    Ready p t base (link initial)

namespace Start
variable (o : Start p base l i r code initial)
include o

theorem parent : outer l = ⟨(stack initial).base,112⟩ := by
  unfold outer Reply.upper Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base+0#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.add_zero]

theorem covers {q} (hit : (stack initial).Contains q) : (outer l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code (ramView p initial) (ramView p (pushState p initial base 13)) := by
  intro q area free
  have frame := (prologue_frame o.entry 13 (by decide)).outside (p.physical q) (by
    rintro ⟨b,hit,same⟩
    have loc := o.covers hit
    have eq := o.distinct q b area (.inl (.inr loc)) same
    exact free (eq.symm ▸ loc))
  exact congrArg (fun v => Option.getD v 0) frame

theorem run : BodyReplay base (link initial) initial (startTrace base initial) (first p base initial l) := by
  have pc := (setup_cursor p initial base).1
  have arg := (setup_cursor p initial base).2.2.2.1.trans o.work
  exact (setup o.entry).1.append (field_call o.region pc arg (o.aligned .field)).1

end Start
end Discv5.OnPing.RISCV64
