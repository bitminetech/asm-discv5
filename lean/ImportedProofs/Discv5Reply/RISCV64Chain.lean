import ImportedProofs.Discv5Reply.RISCV64Exit

noncomputable section

namespace Discv5.Reply.RISCV64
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

structure Trace where
  save : List Access
  finish : List MsgFinish.RISCV64.Access
  setup : List Access
  send : List SendMessage.RISCV64.Event
  restore : List Access

def Trace.steps (e : Trace) :=
  e.save.length + e.finish.length + e.setup.length + (e.send.map SendMessage.RISCV64.Event.steps).sum + e.restore.length

/-- Native instruction sequences between the two linked calls. Each exit
    state is the actual entry state for the next sequence. -/
def Execution (base : Address) (c : SendMessage.RISCV64.Context p l i (loan l code)) (initial : Machine) (e : Trace) (v : Machine) :=
  ∃ u t w z,
    BodyReplay base (link initial) initial e.save u ∧ e.save.length = 16 ∧
    MsgFinish.RISCV64.Completed (childPC base .finishMessage) u t e.finish ∧
    BodyReplay base (link initial) t e.setup w ∧ e.setup.length = 4 ∧
    SendMessage.RISCV64.Execution c w e.send z ∧
    BodyReplay base (link initial) z e.restore v ∧ e.restore.length = 15

structure Interface (base : Address) (r : Request) (c : SendMessage.RISCV64.Context p l i (loan l code)) (initial : Machine) : Prop where
  origin : Start p base l i r code initial
  finish : MsgFinish.RISCV64.ReplyMapping p (first p base initial l) (childPC base .finishMessage) code
  target : c.base = childPC base .send
  returnPC : c.stop = (sitePC base 20)
  host : ∀ t xs, MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs →
    SendMessage.RISCV64.ReplyHost origin.space.valid c (sendCall t base l.scratch.base)
  region : ∀ t xs, MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs →
    ∀ u, Kept t u → u.mem = t.mem → Ready p u base (link initial)
  exit : ∀ t xs, MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs →
    ∀ ys u, SendMessage.RISCV64.Execution c (sendCall t base l.scratch.base) ys u → ExitPlatform p initial u base

theorem sizes (base : Address) (initial : Machine) :
    (startTrace base initial).length = 16 ∧ (sendEvents base).length = 4 ∧ (exitTrace initial base).length = 15 :=
  ⟨rfl,rfl,rfl⟩

end Discv5.Reply.RISCV64
