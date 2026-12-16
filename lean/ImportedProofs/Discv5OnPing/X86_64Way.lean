import ImportedProofs.Discv5OnPing.X86_64Host

namespace Discv5.OnPing.X86_64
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

structure Answer where
  toId : List Access
  idBytes : List ReqidOut.X86_64.Access
  toSeq : List Access
  sequence : List RLPUInt.X86_64.Access
  toIp : List Access
  ip : List RLPBytes.X86_64.Access
  toPort : List Access
  port : List RLPUInt.X86_64.Access
  toReply : List Access
  send : Reply.X86_64.Trace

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

def Answered (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial y : Cpu) (a : Answer) (z : Cpu) : Prop :=
  ∃ n₀ u n₁ w n₂ k n₃ m n₄,
    Replay initial.rip (continuation initial) y a.toId n₀ ∧ a.toId.length = 3 ∧
    ReqidOut.X86_64.Completed n₀ u a.idBytes ∧
    Replay initial.rip (continuation initial) u a.toSeq n₁ ∧ a.toSeq.length = 4 ∧
    RLPUInt.X86_64.Completed n₁ w a.sequence ∧
    Replay initial.rip (continuation initial) w a.toIp n₂ ∧ a.toIp.length = 7 ∧
    RLPBytes.X86_64.Completed n₂ k a.ip ∧
    Replay initial.rip (continuation initial) k a.toPort n₃ ∧ a.toPort.length = 3 ∧
    RLPUInt.X86_64.Completed n₃ m a.port ∧
    Replay initial.rip (continuation initial) m a.toReply n₄ ∧ a.toReply.length = 4 ∧
    Reply.X86_64.Execution c n₄ a.send z

def Execution (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) (e : Trace) (v : Cpu) : Prop :=
  ∃ t y z,
    Probed initial e.probe t y ∧
    (match e.answer with
     | none => selected t = 0#64 ∧ z = y
     | some a => selected t ≠ 0#64 ∧ Answered c initial y a z) ∧
    Replay initial.rip (continuation initial) z e.restore v ∧ e.restore.length = 8

/-- Loader and access conditions apply only at reachable call sites. -/
def Accepted (initial y : Cpu) :=
  ∃ e t, Probed initial e t y ∧ selected t ≠ 0#64

def Identified (initial t : Cpu) :=
  ∃ s xs, Accepted initial s ∧
    ReqidOut.X86_64.Completed (identifierCall initial.rip s) t xs

def Sequenced (l : Layout) (r : Request) (initial t : Cpu) :=
  ∃ s xs, Identified initial s ∧
    RLPUInt.X86_64.Completed (sequenceCall initial.rip l.state r.sequence s) t xs

def Addressed (l : Layout) (r : Request) (initial t : Cpu) :=
  ∃ s xs, Sequenced l r initial s ∧
    RLPBytes.X86_64.Completed (bytesCall initial.rip r.family s) t xs

def Ported (l : Layout) (r : Request) (initial t : Cpu) :=
  ∃ s xs, Addressed l r initial s ∧
    RLPUInt.X86_64.Completed (portCall initial.rip r.portWord s) t xs

structure Interface (auth : MsgFinish.X86_64.Authority) (r : Request) (d : Table) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) : Prop where
  front : Front auth l i r d code initial
  idMap : ∀ s, Accepted initial s →
    ReqidOut.X86_64.TalkMapping (access auth) (identifierCall initial.rip s) code
  seqMap : ∀ s, Identified initial s →
    ScalarMapping auth (sequenceCall initial.rip l.state r.sequence s) code
  ipMap : ∀ s, Sequenced l r initial s →
    BytesMapping auth (bytesCall initial.rip r.family s) code
  portMap : ∀ s, Addressed l r initial s →
    ScalarMapping auth (portCall initial.rip r.portWord s) code
  replyMap : ∀ s, Ported l r initial s →
    Reply.X86_64.TalkHost auth front.origin.space.inner.valid c (replyCall initial.rip s)

end Discv5.OnPing.X86_64
