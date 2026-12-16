import ImportedProofs.Discv5Reply.ARM64Exit

namespace Discv5.Reply.ARM64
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

structure Trace where
  save : List Access
  finish : List MsgFinish.ARM64.Access
  setup : List Access
  send : List SendMessage.ARM64.Event
  restore : List Access

def Trace.steps (e : Trace) :=
  e.save.length + e.finish.length + e.setup.length + (e.send.map SendMessage.ARM64.Event.steps).sum + e.restore.length

/-- Native instruction sequences between the two linked calls. Each exit
    state is the actual entry state for the next sequence. -/
def Execution (c : SendMessage.ARM64.Context l i (loan l code)) (initial : State) (e : Trace) (v : State) :=
  ∃ u t w z,
    Replay initial.pc (continuation initial) initial e.save u ∧ e.save.length = 9 ∧
    MsgFinish.ARM64.Completed u t e.finish ∧
    Replay initial.pc (continuation initial) t e.setup w ∧ e.setup.length = 4 ∧
    SendMessage.ARM64.Execution c w e.send z ∧
    Replay initial.pc (continuation initial) z e.restore v ∧ e.restore.length = 7

structure Interface (r : Request) (c : SendMessage.ARM64.Context l i (loan l code)) (initial : State) : Prop where
  origin : Start l i r code initial
  finish : MsgFinish.ARM64.ReplyMapping (first initial) code
  target : c.base = childPC initial.pc .send
  returnPC : c.stop = (sitePC initial.pc 13)
  host : ∀ t xs, MsgFinish.ARM64.Completed (first initial) t xs →
    SendMessage.ARM64.ReplyHost origin.space.valid c (sendCall initial.pc t)
  exec : ∀ t xs, MsgFinish.ARM64.Completed (first initial) t xs →
    ∀ j : Site, t.mem.canExec (sitePC initial.pc j) 4 = true
  exit : ∀ t xs, MsgFinish.ARM64.Completed (first initial) t xs →
    ∀ ys u, SendMessage.ARM64.Execution c (sendCall initial.pc t) ys u →
    (∀ j : Site, u.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    (∀ q, (stack initial).Contains q → u.mem.canRead q 1 = true)

theorem sizes (initial : State) :
    (startTrace initial).length = 9 ∧ (sendEvents initial.pc).length = 4 ∧ (finishTrace initial).length = 7 :=
  ⟨rfl,rfl,rfl⟩

end Discv5.Reply.ARM64
