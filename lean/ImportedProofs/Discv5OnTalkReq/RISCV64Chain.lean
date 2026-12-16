import ImportedProofs.Discv5OnTalkReq.RISCV64Host
import ImportedProofs.Discv5OnTalkReq.RISCV64Exit

noncomputable section

namespace Discv5.OnTalkReq.RISCV64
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

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

structure Trace where
  save : List Access
  finish : List ReqidOut.RISCV64.Access
  setup : List Access
  send : Reply.RISCV64.Trace
  restore : List Access

def Trace.steps (e : Trace) :=
  e.save.length + e.finish.length + e.setup.length + e.send.steps + e.restore.length

def middle (base : Address) (l : Layout) (id : Id) :=
  storeEvents base (OnTalkReq.destination l id) ++ replyEvents base

def Execution (base : Address) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) (e : Trace) (v : Machine) :=
  ∃ u t w z,
    BodyReplay base (link initial) initial e.save u ∧ e.save.length = 16 ∧
    ReqidOut.RISCV64.Completed (childPC base .identifier) u t e.finish ∧
    BodyReplay base (link initial) t e.setup w ∧ e.setup.length = 6 ∧
    Reply.RISCV64.Execution (childPC base .reply) c w e.send z ∧
    BodyReplay base (link initial) z e.restore v ∧ e.restore.length = 15

structure Interface (base : Address) (id : Id) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) : Prop where
  origin : Start p base l i id code initial
  finish : ReqidOut.RISCV64.TalkMapping p (first p base initial l) (childPC base .identifier) code
  host : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    Reply.RISCV64.TalkHost (childPC base .reply) origin.space.inner.valid c (second p base l id t)
  region : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    ∀ u, Kept t u → u.mem = t.mem → Ready p u base (link initial)
  byte : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    StoreBE.RISCV64.OrdinaryByteWrite (put (prepared t base) .nextPC (sitePC base 18))
      (OnTalkReq.destination l id) (p.physical (OnTalkReq.destination l id))
  resume : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    ∀ u, Kept (appended p t base (OnTalkReq.destination l id)) u → u.mem = (appended p t base (OnTalkReq.destination l id)).mem → Ready p u base (link initial)
  exit : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    ∀ ys v, Reply.RISCV64.Execution (childPC base .reply) c (second p base l id t) ys v → ExitPlatform p initial v base

theorem sizes (base : Address) (initial : Machine) (l : Layout) (id : Id) :
    (startTrace base initial).length = 16 ∧ (middle base l id).length = 6 ∧
    (exitTrace initial base).length = 15 := ⟨rfl,rfl,rfl⟩

end Discv5.OnTalkReq.RISCV64
