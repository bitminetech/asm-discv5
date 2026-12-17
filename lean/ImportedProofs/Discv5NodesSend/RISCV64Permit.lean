import ImportedProofs.Discv5NodesSend.RISCV64Check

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

open SendMessage (Covers Every)
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {v : Machine} {e : Trace}

structure Entry (base : Address) (r : Request) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) : Prop where
  env : Interface base r c initial
  recordText : ∀ k rec s, Selected p base r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] →
      ∀ q, (Discv5.Requirements.ResultRecord.RISCV64.codeExtent (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)).Contains q → code q
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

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

theorem local_safe (g : Interface base r c initial) (run : Execution base c initial e v) :
    Every (Authorized l (callerCode base).Contains) (wrapper e) := by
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

theorem local_private {read write} (g : Interface base r c initial) (run : Execution base c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun f hf n hn => peer.shared _ (g.origin.image _ (safe.fetch f hf n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry base r c initial) (run : Execution base c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun f hf n hn => g.fetch _ (safe.fetch f hf n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.NodesSend.RISCV64
