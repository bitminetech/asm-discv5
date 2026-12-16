import Proofs.Discv5NodesRecordPublicRow
import ImportedProofs.Discv5NodesRecord.RISCV64StageTrace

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

open Discv5.CandidateFind.RISCV64 (lookup needle count slotData request stackPointer)
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

private theorem find_fields (valid : l.Valid)
    (slot : l.lookupIndex = some idx) (initial : Initial l (reader p s) q)
    (before : Unchanged l (reader p u) (reader p s))
    (ready : Buffered d p base s u r 112) :
    let c := sendFind l base u
    stackPointer c = l.childSP ∧
      link c = sitePC base 115 ∧ lookup c = l.lookup ∧ needle c = l.view.base ∧
      lookupAt (reader p c) l.lookup = lookupAt (reader p s) l.lookup ∧
      StagedPeer l (reader p c) r := by
  intro c
  have regs : c.regs.get? .x1 = some (sitePC base 115) ∧
      c.regs.get? .x10 = some l.lookup ∧ c.regs.get? .x11 = some l.view.base ∧
      c.regs.get? .x2 = u.regs.get? .x2 := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_⟩
    all_goals
      simp only [c,sendFind,called]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals exact advance_value _ _ _ _ (by decide)
  obtain ⟨ret,row,query,stackEq⟩ := regs
  refine ⟨?_,?_,?_,?_,before.lookup valid initial slot,ready.peer⟩
  · simp [stackPointer,stackEq,ready.sp]
  · simp [link,ret]
  · simp [lookup,row]
  · simp [needle,query]

theorem SearchRun.trace {ta tb : List CandidateFind.RISCV64.Event}
    (valid : l.Valid)
    (slot : l.lookupIndex = some idx)
    (initial : Initial l (reader p s) q) (other : Initial l (reader p t) q)
    (same : RowPublic l (reader p s) (reader p t))
    (fa : Unchanged l (reader p u) (reader p s)) (fb : Unchanged l (reader p v) (reader p t))
    (left : Buffered d p base s u r 112) (right : Buffered d p base t v r 112)
    (a : SearchRun g u y ta) (b : SearchRun h v z tb) : ta = tb := by
  have ca := find_fields valid slot initial fa left
  have cb := find_fields valid slot other fb right
  obtain ⟨ea,_,_,da,_⟩ := a
  obtain ⟨eb,_,_,db,_⟩ := b
  generalize sendFind l base u = ma at ca ea da
  generalize sendFind l base v = mb at cb eb db
  obtain ⟨spA,retA,rowA,keyA,oldA,peerA⟩ := ca
  obtain ⟨spB,retB,rowB,keyB,oldB,peerB⟩ := cb
  have rows := same.transfer oldA oldB
  have pair := RISCV64.discv5_candidate_find.equal.publicTrace
  simp only [CandidateFind.RISCV64.requirements] at pair
  apply pair _ _ _ _ _ _ _ _ _ ea eb _ da db
  refine ⟨spA.trans spB.symm,
    rowA.trans rowB.symm,keyA.trans keyB.symm,?_,retA.trans retB.symm,?_,?_⟩
  · rw [CandidateFind.RISCV64.count,CandidateFind.RISCV64.count,CandidateFind.RISCV64.countAddress,CandidateFind.RISCV64.countAddress,rowA,rowB]
    exact rows.count
  · intro k hk
    rw [request,request,keyA,keyB]
    exact (peerA.id k hk).trans (peerB.id k hk).symm
  · intro i hi k hk
    rw [CandidateFind.RISCV64.count,CandidateFind.RISCV64.countAddress,rowA] at hi
    rw [slotData,slotData,rowA,rowB]
    exact rows.slot_byte i hi k hk

end Discv5.NodesRecord.RISCV64
