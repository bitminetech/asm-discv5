import ImportedProofs.Discv5NodesSend.Source
import Proofs.Discv5NodesSendARM64Read
import Proofs.Discv5NodesSendARM64Restore
import Equal.Discv5ResultRecordARM64
import Equal.Discv5CopyARM64
import Equal.Discv5RLPUIntARM64
import Equal.Discv5RLPHeaderARM64
import Equal.Discv5ReplyARM64
import Equal.Discv5ReqidOutARM64

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

structure Links : Prop where
  record : Discv5.Requirements.ResultRecord.ARM64.Expected
  copy : Equal Copy.ARM64.requirements
  scalar : Equal RLPUInt.ARM64.requirements
  header : RLPHeader.ARM64.EqualStatement
  finish : Equal ReqidOut.ARM64.requirements
  send : Equal Reply.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_result_record.equal,ARM64.discv5_copy.equal,ARM64.discv5_rlp_uint.equal,
    ARM64.discv5_rlp_header.equal,ARM64.discv5_reqid_out.equal,ARM64.discv5_reply.equal,
    every_call_linked⟩

def first (initial : State) :=
  identifierCall initial.pc (pushed initial 6)

def startTrace (initial : State) :=
  setupTrace initial ++ identifierEvents initial.pc

structure Start (l : Layout) (i : Input) (r : Request)
    (code : Address → Prop) (initial : State) : Prop where
  space : Space l i r code
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = level l
  work : initial.readReg64 .x0 = l.scratch.base
  lo : initial.readReg64 (.gpr 1) = r.lo
  hi : initial.readReg64 (.gpr 2) = r.hi
  total : initial.readReg64 (.gpr 3) = r.total
  size : initial.readReg64 (.gpr 4) = r.size
  input : Reply.Before initial.mem l i
  parsed : Parsed initial.mem l r
  source : Source initial.mem l r
  image : ∀ a, (callerCode initial).Contains a → code a

namespace Start
variable (o : Start l i r code initial)
include o

theorem parent : outer l = ⟨(stack initial).base,96⟩ := by
  unfold outer Reply.upper Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base+0#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.add_zero]

theorem covers {q} (hit : (stack initial).Contains q) : (outer l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code initial.mem (pushed initial 6).mem := by
  intro q _ free
  apply Crypto.ARM64.Imported.read8_of_cell
  exact stack_prefix_outside (bytes := savedBytes initial 6) o.entry (by rw [saved_length])
    (fun h => free (o.covers h))

theorem run : Replay initial.pc (continuation initial) initial (startTrace initial) (first initial) := by

  have cur : Cursor initial 7 (pushed initial 6) :=
    ⟨(setup_cursor initial).1,o.entry.running,caller_image_after_pushes (bytes := savedBytes initial 6)
      o.entry (by rw [saved_length])⟩
  exact (setup o.entry).append (identifier_call o.entry cur)

end Start
end Discv5.NodesSend.ARM64
