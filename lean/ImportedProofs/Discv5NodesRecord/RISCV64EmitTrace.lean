import ImportedProofs.Discv5NodesRecord.RISCV64SearchTrace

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


variable {v y z : Machine} {idx : Nat}
    {g : LookupLoad l p base s} {h : LookupLoad l p base t}

open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

private theorem emit_fields
    (ready : Buffered d p base s u r 116) :
    let c := sendEmit l base u
    Bucket.RISCV64.stackPointer c = l.childSP ∧
      link c = sitePC base 118 ∧ Action.RISCV64.argScratch c = l.workspace.base ∧
      EmitFound.RISCV64.cachedOffset p c = 24#64 ∧ EmitFound.RISCV64.cachedLength p c = d.wire.size := by
  intro c
  have encoded := ENRDecode.decodedRecordEncoding (OnAddNode.selection.mp ready.ok).2.1
  have small := (OnAddNode.valid_length ready.ok).2
  have regs : c.regs.get? .x1 = some (sitePC base 118) ∧
      c.regs.get? .x10 = some l.workspace.base ∧ c.regs.get? .x2 = u.regs.get? .x2 := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_⟩
    all_goals
      simp only [c,sendEmit,called]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals exact advance_value _ _ _ _ (by decide)
  obtain ⟨ret,work,stackEq⟩ := regs
  have scratch : Action.RISCV64.argScratch c = l.workspace.base := by simp [Action.RISCV64.argScratch,work]
  refine ⟨?_,?_,scratch,(emit_cache (p := p) (l := l) (s := c) (r := r) scratch small encoded ready.resident.raw).2⟩
  · simp [Bucket.RISCV64.stackPointer,stackEq,ready.sp]
  · simp [link,ret]

theorem RecordRun.emit_trace {ea eb : EmitFound.RISCV64.Transcript} {ia ib : List CandidateInsert.RISCV64.Access}

    (used : usedAt l (reader p s) = usedAt l (reader p t))
    (left : Buffered d p base s u r 116) (right : Buffered d p base t v r 116)
    (a : RecordRun d r g u y ea ia) (b : RecordRun d r h v z eb ib) : ea = eb := by
  have ca := emit_fields left
  have cb := emit_fields right
  obtain ⟨entryA,_,_,da,_,_,_,_,_,bufA,capA,usedA,_⟩ := a
  obtain ⟨entryB,_,_,db,_,_,_,_,_,bufB,capB,usedB,_⟩ := b
  generalize sendEmit l base u = ma at ca entryA da bufA capA usedA
  generalize sendEmit l base v = mb at cb entryB db bufB capB usedB
  obtain ⟨sa,ra,wa,oa,la⟩ := ca
  obtain ⟨sb,rb,wb,ob,lb⟩ := cb
  have pair := RISCV64.discv5_emit_found.equal.publicTrace
  simp only [EmitFound.RISCV64.requirements] at pair
  apply pair _ _ _ _ _ _ _ _ _ _ _ entryA entryB _ da db
  exact ⟨sa.trans sb.symm,ra.trans rb.symm,wa.trans wb.symm,
    oa.trans ob.symm,la.trans lb.symm,
    bufA.trans bufB.symm,capA.trans capB.symm,usedA.trans (used.trans usedB.symm)⟩

end Discv5.NodesRecord.RISCV64
