import ImportedProofs.Discv5NodesSend.X86_64Check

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

open SendMessage (Covers Every)
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {v : Cpu} {e : Trace}

structure Entry (auth : MsgFinish.X86_64.Authority) (r : Request) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) : Prop where
  env : Interface auth r c initial
  recordText : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] →
      ∀ q, (Discv5.Requirements.ResultRecord.X86_64.codeExtent (recordCall initial.rip (picked initial.rip rec.selector s))).Contains q → code q
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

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

theorem local_safe (g : Interface auth r c initial) (run : Execution c initial e v) :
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

theorem local_private {read write} (g : Interface auth r c initial) (run : Execution c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun n hn => peer.shared _ (g.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry auth r c initial) (run : Execution c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => g.fetch _ (safe.fetch n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.NodesSend.X86_64
