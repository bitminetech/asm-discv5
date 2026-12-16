import Proofs.Discv5NodesRecordPublicRow
import ImportedProofs.Discv5NodesRecord.ARM64StageTrace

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


variable {v y z : State} {idx : Nat}
    {g : LookupLoad l s} {h : LookupLoad l t}

open Discv5.CandidateFind.ARM64 (lookup needle count slotData request returnPC)

private theorem find_fields (valid : l.Valid)
    (slot : l.lookupIndex = some idx) (initial : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    (ready : Buffered d s u r 93) :
    let c := sendFind l s.pc u
    c.pc = childPC s.pc .find ∧ c.sp = l.childSP ∧
      returnPC c = sitePC s.pc 96 ∧ lookup c = l.lookup ∧ needle c = l.view.base ∧
      lookupAt (reader c) l.lookup = lookupAt (reader s) l.lookup ∧
      StagedPeer l (reader c) r := by
  intro c
  exact ⟨rfl,ready.sp,rfl,rfl,rfl,before.lookup valid initial slot,ready.peer⟩

theorem SearchRun.trace {ta tb : List CandidateFind.ARM64.Access}
    (valid : l.Valid) (pc : s.pc = t.pc)
    (slot : l.lookupIndex = some idx)
    (initial : Initial l (reader s) q) (other : Initial l (reader t) q)
    (same : RowPublic l (reader s) (reader t))
    (fa : Unchanged l (reader u) (reader s)) (fb : Unchanged l (reader v) (reader t))
    (left : Buffered d s u r 93) (right : Buffered d t v r 93)
    (a : SearchRun g u y ta) (b : SearchRun h v z tb) : ta = tb := by
  have ca := find_fields valid slot initial fa left
  have cb := find_fields valid slot other fb right
  obtain ⟨ea,_,_,da,_⟩ := a
  obtain ⟨eb,_,_,db,_⟩ := b
  generalize sendFind l s.pc u = ma at ca ea da
  generalize sendFind l t.pc v = mb at cb eb db
  obtain ⟨pcA,spA,retA,rowA,keyA,oldA,peerA⟩ := ca
  obtain ⟨pcB,spB,retB,rowB,keyB,oldB,peerB⟩ := cb
  have rows := same.transfer oldA oldB
  have pair := ARM64.discv5_candidate_find.equal.publicTrace
  simp only [CandidateFind.ARM64.requirements] at pair
  apply pair _ _ _ _ _ _ ea eb _ da db
  refine ⟨by rw [pcA,pcB,pc],spA.trans spB.symm,by rw [retA,retB,pc],
    rowA.trans rowB.symm,keyA.trans keyB.symm,?_,?_,?_⟩
  · rw [count,count,CandidateFind.ARM64.countAddress,CandidateFind.ARM64.countAddress,rowA,rowB]
    exact rows.count
  · intro k hk
    rw [request,request,keyA,keyB]
    exact (peerA.id k hk).trans (peerB.id k hk).symm
  · intro i hi k hk
    rw [count,CandidateFind.ARM64.countAddress,rowA] at hi
    rw [slotData,slotData,rowA,rowB]
    exact rows.slot_byte i hi k hk

end Discv5.NodesRecord.ARM64
