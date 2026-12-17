import ImportedProofs.Discv5NodesRecord.ARM64Receipt

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}

variable {g : LookupLoad l s} {w : WriteLoad d s} {history : LookupHistory}

def lookupLimit := CandidateFind.ARM64.bound + 3046 + CandidateInsert.ARM64.retirementBudget

structure Settled {l : Layout} (d : Descriptor l) (s : State)
    (r : ENRDecode.CheckedRecord) (q : Request) (history : LookupHistory) (t : State) : Prop where
  next : Buffered d s t r 106
  frame : RoutingFrame l (reader t) (reader s)
  result : ∃ action, Outcome next.ok (reader s) q (reader t) action ∧
    Receipt l s r history t action
  bound : history.nested ≤ lookupLimit

theorem RecordRun.settled {idx : Nat} {f : List CandidateFind.ARM64.Access} {events : EmitFound.ARM64.Transcript} {insertions : List CandidateInsert.ARM64.Access}
    (run : RecordRun d r g u t events insertions)
    (v : l.Valid) (h : HeaderEntry l s) (init : Initial l (reader s) q)
    (forward : Forward (inputAt l (reader s) q) r)
    (before : Unchanged l (reader u) (reader s)) (slot : l.lookupIndex = some idx)
    (newPeer : Buffered d s u r 97) (unseen : seenAt l (reader u) = false)
    (findBound : f.length ≤ CandidateFind.ARM64.bound) :
    Settled d s r q (.fresh f events insertions) t := by
  have queue := newPeer.queue_before v h before
  unfold RecordRun at run
  generalize sendEmit l s.pc u = start at run queue
  obtain ⟨entry,b,path,done,bound,afterEmit,kept,identity,result,buf,cap,used,limit,row,
    countedPath,afterCount,frame,update,child,tail,ins,len,next,prior,rows,active⟩ := run
  obtain ⟨outcome,state,actions⟩ := Outcome.fresh next.ok forward v init slot before
    newPeer.peer unseen identity kept frame update prior rows active
  refine ⟨next,state,⟨_,outcome,?_⟩,?_⟩
  · exact ⟨start,b,⟨entry,done⟩,queue,identity,result,buf,cap,used,rfl,actions⟩
  · exact Nat.add_le_add (Nat.add_le_add findBound bound) len

theorem Selection.settled (path : Selection r w u history t)
    (v : l.Valid) (h : HeaderEntry l s) (init : Initial l (reader s) q)
    (forward : Forward (inputAt l (reader s) q) r) :
    Settled d s r q history t := by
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

end Discv5.NodesRecord.ARM64
