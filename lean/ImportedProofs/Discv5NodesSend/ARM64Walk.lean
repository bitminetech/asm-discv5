import ImportedProofs.Discv5NodesSend.ARM64Exit

namespace Discv5.NodesSend.ARM64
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

structure Opening where
  toId : List Access
  idBytes : List ReqidOut.ARM64.Access
  toTotal : List Access
  total : List RLPUInt.ARM64.Access
  toList : List Access
  header : List RLPHeader.ARM64.Access
  beginLoop : List Access

structure Round where
  branch : List Access
  toRecord : List Access
  record : List Discv5.Model.ResultRecord.ARM64.Observation
  toCopy : List Access
  copy : List Copy.ARM64.Observation
  advance : List Access

structure Trace where
  opening : Opening
  rounds : List Round
  last : List Access
  toReply : List Access
  reply : Reply.ARM64.Trace
  restore : List Access

def Opening.steps (e : Opening) := e.toId.length + e.idBytes.length + e.toTotal.length +
  e.total.length + e.toList.length + e.header.length + e.beginLoop.length

def Round.steps (d : Round) := d.branch.length + d.toRecord.length + d.record.length +
  d.toCopy.length + d.copy.length + d.advance.length

def Trace.steps (e : Trace) := e.opening.steps + (e.rounds.map Round.steps).sum +
  e.last.length + e.toReply.length + e.reply.steps + e.restore.length

def more (s : State) := (s.readReg64 (.gpr 19)).toNat < (s.readReg64 (.gpr 20)).toNat

def Opened (initial : State) (e : Opening) (t : State) : Prop :=
  ∃ x u y w z b,
    Replay initial.pc (continuation initial) initial e.toId x ∧ e.toId.length = 13 ∧
    ReqidOut.ARM64.Completed x u e.idBytes ∧
    Replay initial.pc (continuation initial) u e.toTotal y ∧ e.toTotal.length = 2 ∧
    RLPUInt.ARM64.Completed y w e.total ∧
    Replay initial.pc (continuation initial) w e.toList z ∧ e.toList.length = 3 ∧
    RLPHeader.ARM64.Completed z b e.header ∧
    Replay initial.pc (continuation initial) b e.beginLoop t ∧ e.beginLoop.length = 1

def Cycle (initial : State) (s : State) (d : Round) (t : State) : Prop :=
  more s ∧ ∃ y b u z w,
    Replay initial.pc (continuation initial) s d.branch y ∧ d.branch.length = 2 ∧
    Replay initial.pc (continuation initial) y d.toRecord b ∧ d.toRecord.length = 5 ∧
    Discv5.Requirements.ResultRecord.ARM64.Completed b u d.record ∧
    Replay initial.pc (continuation initial) u d.toCopy z ∧ d.toCopy.length = 4 ∧
    Copy.ARM64.Completed z w d.copy ∧
    Replay initial.pc (continuation initial) w d.advance t ∧ d.advance.length = 3

inductive Walk (initial : State) (e : Opening) : List Round → State → Prop where
  | start {s} (opened : Opened initial e s) : Walk initial e [] s
  | step {ds s d t} (before : Walk initial e ds s) (round : Cycle initial s d t) :
      Walk initial e (ds ++ [d]) t

def Execution (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) (e : Trace) (v : State) : Prop :=
  ∃ s y b z,
    Walk initial e.opening e.rounds s ∧ ¬ more s ∧
    Replay initial.pc (continuation initial) s e.last y ∧ e.last.length = 2 ∧
    Replay initial.pc (continuation initial) y e.toReply b ∧ e.toReply.length = 4 ∧
    Reply.ARM64.Execution c b e.reply z ∧
    Replay initial.pc (continuation initial) z e.restore v ∧ e.restore.length = 7

def Identified (_l : Layout) (_r : Request) (initial : State) (t : State) :=
  ∃ xs, ReqidOut.ARM64.Completed (first initial) t xs

def Counted (l : Layout) (r : Request) (initial : State) (t : State) :=
  ∃ s xs, Identified l r initial s ∧ RLPUInt.ARM64.Completed (scalarCall initial.pc s) t xs

def Listed (l : Layout) (r : Request) (initial : State) (t : State) :=
  ∃ s xs, Counted l r initial s ∧ RLPHeader.ARM64.Completed (headerCall initial.pc s) t xs

def Reached (initial : State) (k : Nat) (s : State) :=
  ∃ e ds, Walk initial e ds s ∧ ds.length = k

def Selected (r : Request) (initial : State) (k : Nat) (y : State) :=
  ∃ s, Reached initial k s ∧ y = (tested initial.pc (index r k) r.hi s)

def Borrowed (l : Layout) (r : Request) (initial : State) (k : Nat) (rec : Record) (t : State) :=
  ∃ s xs, Selected r initial k s ∧ Discv5.Requirements.ResultRecord.ARM64.Completed (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) t xs

def Copied (l : Layout) (r : Request) (initial : State) (k : Nat) (rec : Record) (t : State) :=
  ∃ s xs, Borrowed l r initial k rec s ∧ Copy.ARM64.Completed (copyCall initial.pc s) t xs

structure Interface (r : Request) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) : Prop where
  origin : Start l i r code initial
  idMap : ReqidOut.ARM64.TalkMapping (first initial) code
  totalMap : ∀ s, Identified l r initial s →
    ScalarMapping (scalarCall initial.pc s) code
  listMap : ∀ s, Counted l r initial s →
    HeaderMapping (headerCall initial.pc s) code
  recordMap : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → RecordMapping (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s))
  copyMap : ∀ k rec s, Borrowed l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → CopyMapping (copyCall initial.pc s) code
  totalRead : ∀ s, Identified l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  listRead : ∀ s, Counted l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  beginRead : ∀ s, Listed l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  testRead : ∀ k s, Reached initial k s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  recordRead : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  copyRead : ∀ k rec s, Borrowed l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  nextRead : ∀ k rec s, Copied l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  replyRead : ∀ s, Selected r initial r.records.length s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  selector : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → s.mem.canRead (cell l.scratch.base (index r k)) 8 = true
  replyMap : ∀ s, Selected r initial r.records.length s →
    Reply.ARM64.TalkHost origin.space.inner.valid c (replyCall initial.pc s)
  exit : ∀ s, Selected r initial r.records.length s →
    ∀ ys v, Reply.ARM64.Execution c (replyCall initial.pc s) ys v →
    (∀ j : Site, v.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    (∀ q, (stack initial).Contains q → v.mem.canRead q 1 = true)

end Discv5.NodesSend.ARM64
