import ImportedProofs.Discv5OnPing.RISCV64Host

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

structure Answer where
  toId : List Access
  idBytes : List ReqidOut.RISCV64.Access
  toSeq : List Access
  sequence : List RLPUInt.RISCV64.Access
  toIp : List Access
  ip : List RLPBytes.RISCV64.Access
  toPort : List Access
  port : List RLPUInt.RISCV64.Access
  toReply : List Access
  send : Reply.RISCV64.Trace

def Answer.steps (a : Answer) :=
  a.toId.length + a.idBytes.length +
  a.toSeq.length + a.sequence.length +
  a.toIp.length + a.ip.length +
  a.toPort.length + a.port.length +
  a.toReply.length + a.send.steps

structure Trace where
  probe : Probe
  answer : Option Answer
  restore : List Access

def Trace.steps (e : Trace) :=
  e.probe.steps + (e.answer.map Answer.steps).getD 0 + e.restore.length

/-- The actual address family read by the local branch determines the span. -/
def ipSteps (p : Placement) (w : Machine) :=
  if mappedBytes (view p w) ((w.regs.get? .x18).getD 0+8#64) 8 = 4#64 then 6 else 7

def Answered (base : Address) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial y : Machine) (a : Answer) (z : Machine) : Prop :=
  ∃ n₀ u n₁ w n₂ k n₃ m n₄,
    BodyReplay base (link initial) y a.toId n₀ ∧ a.toId.length = 3 ∧
    ReqidOut.RISCV64.Completed (childPC base .identifier) n₀ u a.idBytes ∧
    BodyReplay base (link initial) u a.toSeq n₁ ∧ a.toSeq.length = 3 ∧
    RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) n₁ w a.sequence ∧
    BodyReplay base (link initial) w a.toIp n₂ ∧ a.toIp.length = ipSteps p w ∧
    RLPBytes.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .bytes) n₂ k a.ip ∧
    BodyReplay base (link initial) k a.toPort n₃ ∧ a.toPort.length = 2 ∧
    RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) n₃ m a.port ∧
    BodyReplay base (link initial) m a.toReply n₄ ∧ a.toReply.length = 4 ∧
    Reply.RISCV64.Execution (childPC base .reply) c n₄ a.send z

def Execution (base : Address) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) (e : Trace) (v : Machine) : Prop :=
  ∃ t y z,
    Probed p base initial e.probe t y ∧
    (match e.answer with
     | none => selected t = 0#64 ∧ z = y
     | some a => selected t ≠ 0#64 ∧ Answered base c initial y a z) ∧
    BodyReplay base (link initial) z e.restore v ∧ e.restore.length = 15

/-- Loader and access conditions apply only at reachable call sites. -/
def Accepted (p : Placement) (base : Address) (initial y : Machine) :=
  ∃ e t, Probed p base initial e t y ∧ selected t ≠ 0#64

def Identified (p : Placement) (base : Address) (l : Layout) (initial t : Machine) :=
  ∃ s xs, Accepted p base initial s ∧
    ReqidOut.RISCV64.Completed (childPC base .identifier) (identifierCall s base l.scratch.base) t xs

def Sequenced (p : Placement) (base : Address) (l : Layout) (r : Request) (initial t : Machine) :=
  ∃ s xs, Identified p base l initial s ∧
    RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) (sequenceCall base l.state r.sequence s) t xs

def Addressed (p : Placement) (base : Address) (l : Layout) (r : Request) (initial t : Machine) :=
  ∃ s xs, Sequenced p base l r initial s ∧
    RLPBytes.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .bytes) (bytesCall base (sender l) r.family s) t xs

def Ported (p : Placement) (base : Address) (l : Layout) (r : Request) (initial t : Machine) :=
  ∃ s xs, Addressed p base l r initial s ∧
    RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) (portCall base r.portWord s) t xs

structure Interface (base : Address) (r : Request) (d : Table) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) : Prop where
  front : Front p base l i r d code initial
  drop : ∀ e t y, Probed p base initial e t y → selected t = 0#64 →
    ExitPlatform p initial y base
  idMap : ∀ s, Accepted p base initial s →
    ReqidOut.RISCV64.TalkMapping p (identifierCall s base l.scratch.base) (childPC base .identifier) code
  idRead0 : ∀ s, Accepted p base initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  seqMap : ∀ s, Identified p base l initial s →
    ScalarMapping p (sequenceCall base l.state r.sequence s) (childPC base .scalar) code
  seqRead0 : ∀ s, Identified p base l initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  seqRead1 : ∀ s, Identified p base l initial s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (l.scratch.base+8#64)
  seqRead2 : ∀ s, Identified p base l initial s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (l.state+104#64)
  ipMap : ∀ s, Sequenced p base l r initial s →
    BytesMapping p (bytesCall base (sender l) r.family s) (childPC base .bytes) code
  ipRead0 : ∀ s, Sequenced p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  ipRead1 : ∀ s, Sequenced p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (sender l+8#64)
  portMap : ∀ s, Addressed p base l r initial s →
    ScalarMapping p (portCall base r.portWord s) (childPC base .scalar) code
  portRead0 : ∀ s, Addressed p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  portRead1 : ∀ s, Addressed p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (sender l+0#64)
  replyMap : ∀ s, Ported p base l r initial s →
    Reply.RISCV64.TalkHost (childPC base .reply) front.origin.space.inner.valid c (replyCall s base (atField l (response r).payload.length) l.scratch.base)
  replyRead0 : ∀ s, Ported p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  exit : ∀ s, Ported p base l r initial s →
    ∀ ys v, Reply.RISCV64.Execution (childPC base .reply) c (replyCall s base (atField l (response r).payload.length) l.scratch.base) ys v →
    ExitPlatform p initial v base

end Discv5.OnPing.RISCV64
