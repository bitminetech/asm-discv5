import ImportedProofs.Discv5NodesSend.Source
import Proofs.Discv5NodesSendX86_64Read
import Proofs.Discv5NodesSendX86_64Restore
import Equal.Discv5ResultRecordX86_64
import Equal.Discv5CopyX86_64
import Equal.Discv5RLPUIntX86_64
import Equal.Discv5RLPHeaderX86_64
import Equal.Discv5ReplyX86_64
import Equal.Discv5ReqidOutX86_64

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

structure Links : Prop where
  record : Discv5.Requirements.ResultRecord.X86_64.Expected
  copy : Equal Copy.X86_64.requirements
  scalar : Equal RLPUInt.X86_64.requirements
  header : RLPHeader.X86_64.EqualStatement
  finish : Equal ReqidOut.X86_64.requirements
  send : Equal Reply.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_result_record.equal,X86_64.discv5_copy.equal,X86_64.discv5_rlp_uint.equal,
    X86_64.discv5_rlp_header.equal,X86_64.discv5_reqid_out.equal,X86_64.discv5_reply.equal,
    every_call_site_exact⟩

def first (initial : Cpu) :=
  identifierCall initial.rip (frameState initial)

def startTrace (initial : Cpu) :=
  (prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt 6)]) ++ identifierEvents initial.rip (frameState initial).regs.rsp

structure Start (l : Layout) (i : Input) (r : Request)
    (code : Address → Prop) (initial : Cpu) : Prop where
  exitValid : canonical (sitePC initial.rip 32) = true
  loopValid : canonical (sitePC initial.rip 21) = true
  space : Space l i r code
  entry : SaveEntry initial
  arch : l.isa = .x86_64
  sp : (stack initial).base - 8#64 = level l
  work : initial.regs.rdi = l.scratch.base
  lo : initial.regs.rsi = r.lo
  hi : initial.regs.rdx = r.hi
  total : initial.regs.rcx = r.total
  size : initial.regs.r8 = r.size
  input : Reply.Before (byteView initial.mem) l i
  parsed : Parsed (byteView initial.mem) l r
  source : Source (byteView initial.mem) l r
  image : ∀ a, (callerCode initial).Contains a → code a
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  back : canonical (continuation initial) = true

namespace Start
variable (o : Start l i r code initial)
include o

theorem parent : outer l = ⟨(stack initial).base,64⟩ := by
  unfold outer Reply.upper Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base-8#64+8#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.sub_add_cancel]

theorem covers {q} (hit : (stack initial).Contains q) : (outer l).Contains q := by
  rw [o.parent]
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 56 ≤ 64) _)⟩

theorem save : SaveFrame l code (byteView initial.mem) (byteView (frameState initial).mem) := by
  intro q _ free
  exact spills_outside o.entry 6 (by decide) (fun h => free (o.covers h))

theorem run : Replay initial.rip (continuation initial) initial (startTrace initial) (first initial) := by

  have cur : Cursor initial 7 (frameState initial) :=
    ⟨(setup_cursor initial).1,o.entry.running,afterPush_image o.entry 6 (by decide)⟩
  exact (setup o.entry).append (identifier_call o.entry cur (o.child .identifier))

end Start
end Discv5.NodesSend.X86_64
