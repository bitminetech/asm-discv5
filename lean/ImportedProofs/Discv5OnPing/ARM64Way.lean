import ImportedProofs.Discv5OnPing.ARM64Host

namespace Discv5.OnPing.ARM64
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

structure Answer where
  toId : List Access
  idBytes : List ReqidOut.ARM64.Access
  toSeq : List Access
  sequence : List RLPUInt.ARM64.Access
  toIp : List Access
  ip : List RLPBytes.ARM64.Access
  toPort : List Access
  port : List RLPUInt.ARM64.Access
  toReply : List Access
  send : Reply.ARM64.Trace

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

def Answered (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial y : State) (a : Answer) (z : State) : Prop :=
  ∃ n₀ u n₁ w n₂ k n₃ m n₄,
    Replay initial.pc (continuation initial) y a.toId n₀ ∧ a.toId.length = 3 ∧
    ReqidOut.ARM64.Completed n₀ u a.idBytes ∧
    Replay initial.pc (continuation initial) u a.toSeq n₁ ∧ a.toSeq.length = 3 ∧
    RLPUInt.ARM64.Completed n₁ w a.sequence ∧
    Replay initial.pc (continuation initial) w a.toIp n₂ ∧ a.toIp.length = 7 ∧
    RLPBytes.ARM64.Completed n₂ k a.ip ∧
    Replay initial.pc (continuation initial) k a.toPort n₃ ∧ a.toPort.length = 2 ∧
    RLPUInt.ARM64.Completed n₃ m a.port ∧
    Replay initial.pc (continuation initial) m a.toReply n₄ ∧ a.toReply.length = 4 ∧
    Reply.ARM64.Execution c n₄ a.send z

def Execution (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) (e : Trace) (v : State) : Prop :=
  ∃ t y z,
    Probed initial e.probe t y ∧
    (match e.answer with
     | none => selected t = 0#64 ∧ z = y
     | some a => selected t ≠ 0#64 ∧ Answered c initial y a z) ∧
    Replay initial.pc (continuation initial) z e.restore v ∧ e.restore.length = 7

/-- Loader and access conditions apply only at reachable call sites. -/
def Accepted (initial y : State) :=
  ∃ e t, Probed initial e t y ∧ selected t ≠ 0#64

def Identified (initial t : State) :=
  ∃ s xs, Accepted initial s ∧
    ReqidOut.ARM64.Completed (identifierCall initial.pc s) t xs

def Sequenced (l : Layout) (r : Request) (initial t : State) :=
  ∃ s xs, Identified initial s ∧
    RLPUInt.ARM64.Completed (sequenceCall initial.pc l.state r.sequence s) t xs

def Addressed (l : Layout) (r : Request) (initial t : State) :=
  ∃ s xs, Sequenced l r initial s ∧
    RLPBytes.ARM64.Completed (bytesCall initial.pc r.family s) t xs

def Ported (l : Layout) (r : Request) (initial t : State) :=
  ∃ s xs, Addressed l r initial s ∧
    RLPUInt.ARM64.Completed (portCall initial.pc r.portWord s) t xs

structure Interface (r : Request) (d : Table) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) : Prop where
  front : Front l i r d code initial
  drop : ∀ e t y, Probed initial e t y → selected t = 0#64 →
    ∀ q, (stack initial).Contains q → y.mem.canRead q 1 = true
  idMap : ∀ s, Accepted initial s →
    ReqidOut.ARM64.TalkMapping (identifierCall initial.pc s) code
  idRead0 : ∀ s, Accepted initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  seqMap : ∀ s, Identified initial s →
    ScalarMapping (sequenceCall initial.pc l.state r.sequence s) code
  seqRead0 : ∀ s, Identified initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  seqRead1 : ∀ s, Identified initial s →
    s.mem.canRead (l.scratch.base+8#64) 8 = true
  seqRead2 : ∀ s, Identified initial s →
    s.mem.canRead (l.state+104#64) 8 = true
  ipMap : ∀ s, Sequenced l r initial s →
    BytesMapping (bytesCall initial.pc r.family s) code
  ipRead0 : ∀ s, Sequenced l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  ipRead1 : ∀ s, Sequenced l r initial s →
    s.mem.canRead (sender l+8#64) 8 = true
  portMap : ∀ s, Addressed l r initial s →
    ScalarMapping (portCall initial.pc r.portWord s) code
  portRead0 : ∀ s, Addressed l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  portRead1 : ∀ s, Addressed l r initial s →
    s.mem.canRead (sender l+0#64) 8 = true
  replyMap : ∀ s, Ported l r initial s →
    Reply.ARM64.TalkHost front.origin.space.inner.valid c (replyCall initial.pc s)
  replyRead0 : ∀ s, Ported l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  exit : ∀ s, Ported l r initial s →
    ∀ ys v, Reply.ARM64.Execution c (replyCall initial.pc s) ys v →
    (∀ j : Site, v.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    (∀ q, (stack initial).Contains q → v.mem.canRead q 1 = true)

end Discv5.OnPing.ARM64
