import ImportedProofs.Discv5NodesSend.RISCV64Exit

noncomputable section

namespace Discv5.NodesSend.RISCV64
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

structure Opening where
  toId : List Access
  idBytes : List ReqidOut.RISCV64.Access
  toTotal : List Access
  total : List RLPUInt.RISCV64.Access
  toList : List Access
  header : List RLPHeader.RISCV64.Access
  beginLoop : List Access

structure Round where
  branch : List Access
  toRecord : List Access
  record : List Discv5.Model.ResultRecord.RISCV64.Observation
  toCopy : List Access
  copy : List Copy.RISCV64.Access
  advance : List Access

structure Trace where
  opening : Opening
  rounds : List Round
  last : List Access
  toReply : List Access
  reply : Reply.RISCV64.Trace
  restore : List Access

def Opening.steps (e : Opening) := e.toId.length + e.idBytes.length + e.toTotal.length +
  e.total.length + e.toList.length + e.header.length + e.beginLoop.length

def Round.steps (d : Round) := d.branch.length + d.toRecord.length + d.record.length +
  d.toCopy.length + d.copy.length + d.advance.length

def Trace.steps (e : Trace) := e.opening.steps + (e.rounds.map Round.steps).sum +
  e.last.length + e.toReply.length + e.reply.steps + e.restore.length

def more (s : Machine) := ((s.regs.get? .x9).getD 0).toNat < ((s.regs.get? .x18).getD 0).toNat

def Opened (p : Placement) (base : Address) (initial : Machine) (e : Opening) (t : Machine) : Prop :=
  ∃ x u y w z b,
    BodyReplay base (link initial) initial e.toId x ∧ e.toId.length = 20 ∧
    ReqidOut.RISCV64.Completed (childPC base .identifier) x u e.idBytes ∧
    BodyReplay base (link initial) u e.toTotal y ∧ e.toTotal.length = 2 ∧
    RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) y w e.total ∧
    BodyReplay base (link initial) w e.toList z ∧ e.toList.length = 3 ∧
    RLPHeader.RISCV64.Completed (scalarLayout p) (childPC base .header) z b e.header ∧
    BodyReplay base (link initial) b e.beginLoop t ∧ e.beginLoop.length = 1

def Cycle (base : Address) (initial : Machine) (s : Machine) (d : Round) (t : Machine) : Prop :=
  more s ∧ ∃ y b u z w,
    BodyReplay base (link initial) s d.branch y ∧ d.branch.length = 1 ∧
    BodyReplay base (link initial) y d.toRecord b ∧ d.toRecord.length = 8 ∧
    Discv5.Requirements.ResultRecord.RISCV64.Completed b u d.record ∧
    BodyReplay base (link initial) u d.toCopy z ∧ d.toCopy.length = 4 ∧
    Copy.RISCV64.Call (childPC base .copy) z w d.copy ∧
    BodyReplay base (link initial) w d.advance t ∧ d.advance.length = 3

inductive Walk (p : Placement) (base : Address) (initial : Machine) (e : Opening) : List Round → Machine → Prop where
  | start {s} (opened : Opened p base initial e s) : Walk p base initial e [] s
  | step {ds s d t} (before : Walk p base initial e ds s) (round : Cycle base initial s d t) :
      Walk p base initial e (ds ++ [d]) t

def Execution (base : Address) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) (e : Trace) (v : Machine) : Prop :=
  ∃ s y b z,
    Walk p base initial e.opening e.rounds s ∧ ¬ more s ∧
    BodyReplay base (link initial) s e.last y ∧ e.last.length = 1 ∧
    BodyReplay base (link initial) y e.toReply b ∧ e.toReply.length = 4 ∧
    Reply.RISCV64.Execution (childPC base .reply) c b e.reply z ∧
    BodyReplay base (link initial) z e.restore v ∧ e.restore.length = 15

def Identified (p : Placement) (base : Address) (l : Layout) (r : Request) (initial : Machine) (t : Machine) :=
  ∃ xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l r) t xs

def Counted (p : Placement) (base : Address) (l : Layout) (r : Request) (initial : Machine) (t : Machine) :=
  ∃ s xs, Identified p base l r initial s ∧ RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) (scalarCall s base r.total) t xs

def Listed (p : Placement) (base : Address) (l : Layout) (r : Request) (initial : Machine) (t : Machine) :=
  ∃ s xs, Counted p base l r initial s ∧ RLPHeader.RISCV64.Completed (scalarLayout p) (childPC base .header) (headerCall s base r.size) t xs

def Reached (p : Placement) (base : Address) (initial : Machine) (k : Nat) (s : Machine) :=
  ∃ e ds, Walk p base initial e ds s ∧ ds.length = k

def Selected (p : Placement) (base : Address) (r : Request) (initial : Machine) (k : Nat) (y : Machine) :=
  ∃ s, Reached p base initial k s ∧ y = (tested base (index r k) r.hi s)

def Borrowed (p : Placement) (base : Address) (l : Layout) (r : Request) (initial : Machine) (k : Nat) (rec : Record) (t : Machine) :=
  ∃ s xs, Selected p base r initial k s ∧ Discv5.Requirements.ResultRecord.RISCV64.Completed (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) t xs

def Copied (p : Placement) (base : Address) (l : Layout) (r : Request) (initial : Machine) (k : Nat) (rec : Record) (t : Machine) :=
  ∃ s xs, Borrowed p base l r initial k rec s ∧ Copy.RISCV64.Call (childPC base .copy) (copyCall s base rec.size (rec.ptr l) (atField l (assembled r k).length)) t xs

structure Interface (base : Address) (r : Request) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) : Prop where
  origin : Start p base l i r code initial
  idMap : ReqidOut.RISCV64.TalkMapping p (first p base initial l r) (childPC base .identifier) code
  totalMap : ∀ s, Identified p base l r initial s →
    ScalarMapping p (scalarCall s base r.total) (childPC base .scalar) code
  listMap : ∀ s, Counted p base l r initial s →
    HeaderMapping p (headerCall s base r.size) (childPC base .header) code
  recordMap : ∀ k rec s, Selected p base r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → RecordMapping p (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)
  copyMap : ∀ k rec s, Borrowed p base l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → CopyMapping p base (copyCall s base rec.size (rec.ptr l) (atField l (assembled r k).length)) code
  totalRead : ∀ s, Identified p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  listRead : ∀ s, Counted p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  beginRead : ∀ s, Listed p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  testRead : ∀ k s, Reached p base initial k s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  recordRead : ∀ k rec s, Selected p base r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  copyRead : ∀ k rec s, Borrowed p base l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  nextRead : ∀ k rec s, Copied p base l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  replyRead : ∀ s, Selected p base r initial r.records.length s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  selector : ∀ k rec s, Selected p base r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ u, Kept s u → u.mem = s.mem → WordRead p u (cell l.scratch.base (index r k))
  replyMap : ∀ s, Selected p base r initial r.records.length s →
    Reply.RISCV64.TalkHost (childPC base .reply) origin.space.inner.valid c (replyCall s base l.scratch.base (atField l (response r).payload.length))
  exit : ∀ s, Selected p base r initial r.records.length s →
    ∀ ys v, Reply.RISCV64.Execution (childPC base .reply) c (replyCall s base l.scratch.base (atField l (response r).payload.length)) ys v →
    ExitPlatform p initial v base

end Discv5.NodesSend.RISCV64
