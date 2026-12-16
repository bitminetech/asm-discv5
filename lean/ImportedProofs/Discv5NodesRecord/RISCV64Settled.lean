import ImportedProofs.Discv5NodesRecord.RISCV64Receipt

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

variable {g : LookupLoad l p base s} {w : WriteLoad d p base s} {history : LookupHistory}

def lookupLimit := CandidateFind.RISCV64.bound + 5000 + 26000

structure Settled {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s : Machine)
    (r : ENRDecode.CheckedRecord) (q : Request) (history : LookupHistory) (t : Machine) : Prop where
  next : Buffered d p base s t r 125
  frame : RoutingFrame l (reader p t) (reader p s)
  result : ∃ action, Outcome next.ok (reader p s) q (reader p t) action ∧
    Receipt l p base s r history t action
  bound : history.nested ≤ lookupLimit

theorem RecordRun.settled {idx : Nat} {f : List CandidateFind.RISCV64.Event} {events : EmitFound.RISCV64.Transcript} {insertions : List CandidateInsert.RISCV64.Access}
    (run : RecordRun d r g u t events insertions)
    (v : l.Valid) (h : HeaderEntry l p s base) (init : Initial l (reader p s) q)
    (forward : Forward (inputAt l (reader p s) q) r)
    (before : Unchanged l (reader p u) (reader p s)) (slot : l.lookupIndex = some idx)
    (newPeer : Buffered d p base s u r 116) (unseen : seenAt l (reader p u) = false)
    (findBound : f.length ≤ CandidateFind.RISCV64.bound) :
    Settled d p base s r q (.fresh f events insertions) t := by
  have queue := newPeer.queue_before v h before
  unfold RecordRun at run
  generalize sendEmit l base u = start at run queue
  obtain ⟨entry,b,path,done,bound,afterEmit,kept,identity,result,buf,cap,used,limit,row,
    countedPath,afterCount,frame,update,child,tail,ins,len,next,prior,rows,active⟩ := run
  obtain ⟨outcome,state,actions⟩ := Outcome.fresh next.ok forward v init slot before
    newPeer.peer unseen identity kept frame update prior rows active
  refine ⟨next,state,⟨_,outcome,?_⟩,?_⟩
  · exact ⟨start,b,done,queue,identity,result,buf,cap,used,rfl,actions⟩
  · exact Nat.add_le_add (Nat.add_le_add findBound bound) len

theorem Selection.settled (path : Selection r w u history t)
    (v : l.Valid) (h : HeaderEntry l p s base) (init : Initial l (reader p s) q)
    (forward : Forward (inputAt l (reader p s) q) r) :
    Settled d p base s r q history t := by
  obtain ⟨_,_,same,run⟩ := path
  cases run with
  | absent slot next =>
    exact ⟨next,same.routing,⟨none,Outcome.absent next.ok forward slot,rfl,
      fun a hit => same a (.inr (.inr hit))⟩,Nat.zero_le _⟩
  | known slot _ search next seen =>
    obtain ⟨stable,bound⟩ := search.stable
    exact ⟨next,stable.routing,
      ⟨none,Outcome.known next.ok forward v init slot stable next.peer seen,rfl,
        fun a hit => stable a (.inr (.inr hit))⟩,
      bound.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩
  | fresh slot _ search newPeer unseen recorded =>
    obtain ⟨stable,bound⟩ := search.stable
    exact recorded.settled v h init forward stable slot newPeer unseen bound

end Discv5.NodesRecord.RISCV64
