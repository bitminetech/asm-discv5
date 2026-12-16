import ImportedProofs.Discv5OnTalkReq.X86_64Host
import ImportedProofs.Discv5OnTalkReq.X86_64Exit

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

structure Trace where
  save : List Access
  finish : List ReqidOut.X86_64.Access
  setup : List Access
  send : Reply.X86_64.Trace
  restore : List Access

def Trace.steps (e : Trace) :=
  e.save.length + e.finish.length + e.setup.length + e.send.steps + e.restore.length

def middle (base sp : Address) (l : Layout) (id : Id) :=
  storeEvents base (OnTalkReq.destination l id) ++ replyEvents base sp

def Execution (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) (e : Trace) (v : Cpu) :=
  ∃ u t w z,
    Replay initial.rip (continuation initial) initial e.save u ∧ e.save.length = 9 ∧
    ReqidOut.X86_64.Completed u t e.finish ∧
    Replay initial.rip (continuation initial) t e.setup w ∧ e.setup.length = 5 ∧
    Reply.X86_64.Execution c w e.send z ∧
    Replay initial.rip (continuation initial) z e.restore v ∧ e.restore.length = 8

structure Interface (auth : MsgFinish.X86_64.Authority) (id : Id) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) : Prop where
  origin : Start l i id code initial
  finish : ReqidOut.X86_64.TalkMapping (access auth) (first initial) code
  host : ∀ t xs, ReqidOut.X86_64.Completed (first initial) t xs →
    Reply.X86_64.TalkHost auth origin.space.inner.valid c (second initial.rip t)
  text : ∀ q, (callerCode initial).Contains q → auth.executable q ∧ X86.canonical q = true
  stack : ∀ q, (outer l).Contains q ∨ nested l q →
    auth.readable q ∧ auth.writable q ∧ X86.canonical q = true
  byte : auth.writable (OnTalkReq.destination l id) ∧ X86.canonical (OnTalkReq.destination l id) = true
  returnPCAllowed : auth.executable (continuation initial)

theorem sizes (initial : Cpu) (l : Layout) (id : Id) :
    (startTrace initial).length = 9 ∧ (middle initial.rip (stack initial).base l id).length = 5 ∧
    (finishTrace initial).length = 8 := ⟨rfl,rfl,rfl⟩

end Discv5.OnTalkReq.X86_64
