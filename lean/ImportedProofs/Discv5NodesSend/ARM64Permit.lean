import ImportedProofs.Discv5NodesSend.ARM64Check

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

open SendMessage (Covers Every)
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {v : State} {e : Trace}

structure Entry (r : Request) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) : Prop where
  env : Interface r c initial
  recordText : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] →
      ∀ q, (Discv5.Requirements.ResultRecord.ARM64.codeExtent (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s))).Contains q → code q
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def Round.localOps (d : Round) := d.branch ++ d.toRecord ++ d.toCopy ++ d.advance

def wrapper (e : Trace) :=
  (e.opening.toId ++ e.opening.toTotal ++ e.opening.toList ++ e.opening.beginLoop) ++
    e.rounds.flatMap Round.localOps ++ (e.last ++ e.toReply) ++ e.restore

private theorem across {α β : Type} {op : α → List β} {ok : β → Prop} {xs : List α}
    (each : ∀ x ∈ xs, Every ok (op x)) : Every ok (xs.flatMap op) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact (each x (by simp)).append (ih (fun y hy => each y (List.mem_cons_of_mem _ hy)))

theorem local_safe (g : Interface r c initial) (run : Execution c initial e v) :
    Every (Authorized l (callerCode initial).Contains) (wrapper e) := by
  have out := decompose g run
  obtain ⟨_,_,_,path⟩ := out.walk.opened
  have o := g.origin
  rw [wrapper,path.idSegment,path.totalSegment,path.listSegment,path.beginTrace,out.branch,out.call,out.restore]
  apply Every.append _ (checked_end o)
  apply Every.append _ (checked_last o)
  apply Every.append (checked_front o)
  apply across
  intro d hit
  obtain ⟨j,bound,rfl⟩ := List.getElem_of_mem hit
  obtain ⟨branch,fit,_,_,_,part⟩ := out.walk.parts j bound
  rw [Round.localOps,branch,part.toRecord,part.toCopy,part.advance]
  exact checked_round o fit

theorem local_private {read write} (g : Interface r c initial) (run : Execution c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun n hn => peer.shared _ (g.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry r c initial) (run : Execution c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => g.fetch _ (safe.fetch n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.NodesSend.ARM64
