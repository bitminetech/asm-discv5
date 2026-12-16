import ImportedProofs.Discv5OnTalkReq.ARM64Host
import ImportedProofs.Discv5OnTalkReq.ARM64Exit

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

structure Trace where
  save : List Access
  finish : List ReqidOut.ARM64.Access
  setup : List Access
  send : Reply.ARM64.Trace
  restore : List Access

def Trace.steps (e : Trace) :=
  e.save.length + e.finish.length + e.setup.length + e.send.steps + e.restore.length

def middle (base : Address) (l : Layout) (id : Id) :=
  storeEvents base (OnTalkReq.destination l id) ++ replyEvents base

def Execution (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) (e : Trace) (v : State) :=
  ∃ u t w z,
    Replay initial.pc (continuation initial) initial e.save u ∧ e.save.length = 9 ∧
    ReqidOut.ARM64.Completed u t e.finish ∧
    Replay initial.pc (continuation initial) t e.setup w ∧ e.setup.length = 6 ∧
    Reply.ARM64.Execution c w e.send z ∧
    Replay initial.pc (continuation initial) z e.restore v ∧ e.restore.length = 7

structure Interface (id : Id) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) : Prop where
  origin : Start l i id code initial
  finish : ReqidOut.ARM64.TalkMapping (first initial) code
  host : ∀ t xs, ReqidOut.ARM64.Completed (first initial) t xs →
    Reply.ARM64.TalkHost origin.space.inner.valid c (second initial.pc t)
  exec : ∀ t xs, ReqidOut.ARM64.Completed (first initial) t xs →
    (∀ j : Site, t.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    t.mem.canWrite (OnTalkReq.destination l id) 1 = true
  exit : ∀ t xs, ReqidOut.ARM64.Completed (first initial) t xs →
    ∀ ys v, Reply.ARM64.Execution c (second initial.pc t) ys v →
    (∀ j : Site, v.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    (∀ q, (stack initial).Contains q → v.mem.canRead q 1 = true)

theorem sizes (initial : State) (l : Layout) (id : Id) :
    (startTrace initial).length = 9 ∧ (middle initial.pc l id).length = 6 ∧
    (finishTrace initial).length = 7 := ⟨rfl,rfl,rfl⟩

end Discv5.OnTalkReq.ARM64
