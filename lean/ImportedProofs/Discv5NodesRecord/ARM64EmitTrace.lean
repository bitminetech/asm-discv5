import ImportedProofs.Discv5NodesRecord.ARM64SearchTrace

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


private theorem emit_fields
    (ready : Buffered d s u r 97) :
    let c := sendEmit l s.pc u
    c.pc = childPC s.pc .emit ∧ c.sp = l.childSP ∧
      EmitFound.ARM64.continuation c = sitePC s.pc 99 ∧ EmitFound.ARM64.scratch c = l.workspace.base ∧
      EmitFound.ARM64.cachedOffset c = 24#64 ∧ EmitFound.ARM64.cachedLength c = d.wire.size := by
  intro c
  have encoded := ENRDecode.decodedRecordEncoding (OnAddNode.selection.mp ready.ok).2.1
  have small := (OnAddNode.valid_length ready.ok).2
  exact ⟨rfl,ready.sp,rfl,rfl,(emit_cache (l := l) (s := c) (r := r) rfl small encoded ready.resident.raw).2⟩

theorem RecordRun.emit_trace {ea eb : EmitFound.ARM64.Transcript} {ia ib : List CandidateInsert.ARM64.Access}
     (pc : s.pc = t.pc)
    (used : usedAt l (reader s) = usedAt l (reader t))
    (left : Buffered d s u r 97) (right : Buffered d t v r 97)
    (a : RecordRun d r g u y ea ia) (b : RecordRun d r h v z eb ib) : ea = eb := by
  have ca := emit_fields left
  have cb := emit_fields right
  obtain ⟨entryA,_,_,da,_,_,_,_,_,bufA,capA,usedA,_⟩ := a
  obtain ⟨entryB,_,_,db,_,_,_,_,_,bufB,capB,usedB,_⟩ := b
  generalize sendEmit l s.pc u = ma at ca entryA da bufA capA usedA
  generalize sendEmit l t.pc v = mb at cb entryB db bufB capB usedB
  obtain ⟨pcA,sa,ra,wa,oa,la⟩ := ca
  obtain ⟨pcB,sb,rb,wb,ob,lb⟩ := cb
  have pair := ARM64.discv5_emit_found.equal.publicTrace
  simp only [EmitFound.ARM64.requirements] at pair
  apply pair _ _ _ _ _ _ _ entryA entryB _ da db
  exact ⟨by rw [pcA,pcB,pc],sa.trans sb.symm,by rw [ra,rb,pc],wa.trans wb.symm,
    la.trans lb.symm,oa.trans ob.symm,congrArg (fun a => a + 16#64) (wa.trans wb.symm),
    bufA.trans bufB.symm,capA.trans capB.symm,usedA.trans (used.trans usedB.symm)⟩

end Discv5.NodesRecord.ARM64
