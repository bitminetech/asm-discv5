import ImportedProofs.Discv5NodesSend.X86_64Exit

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

structure Opening where
  toId : List Access
  idBytes : List ReqidOut.X86_64.Access
  toTotal : List Access
  total : List RLPUInt.X86_64.Access
  toList : List Access
  header : List RLPHeader.X86_64.Access
  beginLoop : List Access

structure Round where
  branch : List Access
  toRecord : List Access
  record : List Discv5.Model.ResultRecord.X86_64.Observation
  toCopy : List Access
  copy : List Copy.X86_64.Observation
  advance : List Access

structure Trace where
  opening : Opening
  rounds : List Round
  last : List Access
  toReply : List Access
  reply : Reply.X86_64.Trace
  restore : List Access

def Opening.steps (e : Opening) := e.toId.length + e.idBytes.length + e.toTotal.length +
  e.total.length + e.toList.length + e.header.length + e.beginLoop.length

def Round.steps (d : Round) := d.branch.length + d.toRecord.length + d.record.length +
  d.toCopy.length + d.copy.length + d.advance.length

def Trace.steps (e : Trace) := e.opening.steps + (e.rounds.map Round.steps).sum +
  e.last.length + e.toReply.length + e.reply.steps + e.restore.length

def more (s : Cpu) := s.regs.rbx.toNat < s.regs.rbp.toNat

def Opened (initial : Cpu) (e : Opening) (t : Cpu) : Prop :=
  ∃ x u y w z b,
    Replay initial.rip (continuation initial) initial e.toId x ∧ e.toId.length = 13 ∧
    ReqidOut.X86_64.Completed x u e.idBytes ∧
    Replay initial.rip (continuation initial) u e.toTotal y ∧ e.toTotal.length = 3 ∧
    RLPUInt.X86_64.Completed y w e.total ∧
    Replay initial.rip (continuation initial) w e.toList z ∧ e.toList.length = 4 ∧
    RLPHeader.X86_64.Completed z b e.header ∧
    Replay initial.rip (continuation initial) b e.beginLoop t ∧ e.beginLoop.length = 1

def Cycle (initial : Cpu) (s : Cpu) (d : Round) (t : Cpu) : Prop :=
  more s ∧ ∃ y b u z w,
    Replay initial.rip (continuation initial) s d.branch y ∧ d.branch.length = 2 ∧
    Replay initial.rip (continuation initial) y d.toRecord b ∧ d.toRecord.length = 3 ∧
    Discv5.Requirements.ResultRecord.X86_64.Completed b u d.record ∧
    Replay initial.rip (continuation initial) u d.toCopy z ∧ d.toCopy.length = 3 ∧
    Copy.X86_64.Completed z w d.copy ∧
    Replay initial.rip (continuation initial) w d.advance t ∧ d.advance.length = 3

inductive Walk (initial : Cpu) (e : Opening) : List Round → Cpu → Prop where
  | start {s} (opened : Opened initial e s) : Walk initial e [] s
  | step {ds s d t} (before : Walk initial e ds s) (round : Cycle initial s d t) :
      Walk initial e (ds ++ [d]) t

def Execution (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) (e : Trace) (v : Cpu) : Prop :=
  ∃ s y b z,
    Walk initial e.opening e.rounds s ∧ ¬ more s ∧
    Replay initial.rip (continuation initial) s e.last y ∧ e.last.length = 2 ∧
    Replay initial.rip (continuation initial) y e.toReply b ∧ e.toReply.length = 4 ∧
    Reply.X86_64.Execution c b e.reply z ∧
    Replay initial.rip (continuation initial) z e.restore v ∧ e.restore.length = 8

def Identified (_l : Layout) (_r : Request) (initial : Cpu) (t : Cpu) :=
  ∃ xs, ReqidOut.X86_64.Completed (first initial) t xs

def Counted (l : Layout) (r : Request) (initial : Cpu) (t : Cpu) :=
  ∃ s xs, Identified l r initial s ∧ RLPUInt.X86_64.Completed (scalarCall initial.rip s) t xs

def Listed (l : Layout) (r : Request) (initial : Cpu) (t : Cpu) :=
  ∃ s xs, Counted l r initial s ∧ RLPHeader.X86_64.Completed (headerCall initial.rip s) t xs

def Reached (initial : Cpu) (k : Nat) (s : Cpu) :=
  ∃ e ds, Walk initial e ds s ∧ ds.length = k

def Selected (r : Request) (initial : Cpu) (k : Nat) (y : Cpu) :=
  ∃ s, Reached initial k s ∧ y = (tested initial.rip (index r k) r.hi s)

def Borrowed (_l : Layout) (r : Request) (initial : Cpu) (k : Nat) (rec : Record) (t : Cpu) :=
  ∃ s xs, Selected r initial k s ∧ Discv5.Requirements.ResultRecord.X86_64.Completed (recordCall initial.rip (picked initial.rip rec.selector s)) t xs

def Copied (l : Layout) (r : Request) (initial : Cpu) (k : Nat) (rec : Record) (t : Cpu) :=
  ∃ s xs, Borrowed l r initial k rec s ∧ Copy.X86_64.Completed (copyCall initial.rip s) t xs

structure Interface (auth : MsgFinish.X86_64.Authority) (r : Request) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) : Prop where
  origin : Start l i r code initial
  idMap : ReqidOut.X86_64.TalkMapping (access auth) (first initial) code
  totalMap : ∀ s, Identified l r initial s →
    ScalarMapping auth (scalarCall initial.rip s) code
  listMap : ∀ s, Counted l r initial s →
    HeaderMapping auth (headerCall initial.rip s) code
  recordMap : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → RecordMapping auth (recordCall initial.rip (picked initial.rip rec.selector s))
  copyMap : ∀ k rec s, Borrowed l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → CopyMapping auth (copyCall initial.rip s) code
  replyMap : ∀ s, Selected r initial r.records.length s →
    Reply.X86_64.TalkHost auth origin.space.inner.valid c (replyCall initial.rip s)

end Discv5.NodesSend.X86_64
