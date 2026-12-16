import ImportedProofs.Discv5Reply.X86_64Exit

namespace Discv5.Reply.X86_64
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

structure Trace where
  save : List Access
  finish : List MsgFinish.X86_64.Access
  setup : List Access
  send : List SendMessage.X86_64.Event
  restore : List Access

def Trace.steps (e : Trace) :=
  e.save.length + e.finish.length + e.setup.length + (e.send.map SendMessage.X86_64.Event.steps).sum + e.restore.length

/-- Native instruction sequences between the two linked calls. Each exit
    state is the actual entry state for the next sequence. -/
def Execution (c : SendMessage.X86_64.Context l i (loan l code)) (initial : Cpu) (e : Trace) (v : Cpu) :=
  ∃ u t w z,
    Replay initial.rip (continuation initial) initial e.save u ∧ e.save.length = 9 ∧
    MsgFinish.X86_64.Completed u t e.finish ∧
    Replay initial.rip (continuation initial) t e.setup w ∧ e.setup.length = 4 ∧
    SendMessage.X86_64.Execution c w e.send z ∧
    Replay initial.rip (continuation initial) z e.restore v ∧ e.restore.length = 8

structure Interface (auth : MsgFinish.X86_64.Authority) (r : Request) (c : SendMessage.X86_64.Context l i (loan l code)) (initial : Cpu) : Prop where
  origin : Start l i r code initial
  finish : MsgFinish.X86_64.ReplyMapping auth (first initial) code
  target : c.base = childPC initial.rip .send
  returnPC : c.stop = (sitePC initial.rip 13)
  host : ∀ t xs, MsgFinish.X86_64.Completed (first initial) t xs →
    SendMessage.X86_64.ReplyHost origin.space.valid c (sendCall initial.rip t)
  text : ∀ q, (callerCode initial).Contains q → auth.executable q ∧ X86.canonical q = true
  stack : ∀ q, (upper l).Contains q ∨ l.stack.Contains q →
    auth.readable q ∧ auth.writable q ∧ X86.canonical q = true
  returnPCAllowed : auth.executable (continuation initial)

theorem sizes (initial : Cpu) :
    (startTrace initial).length = 9 ∧ (sendEvents initial.rip (stack initial).base).length = 4 ∧ (finishTrace initial).length = 8 :=
  ⟨rfl,rfl,rfl⟩

end Discv5.Reply.X86_64
