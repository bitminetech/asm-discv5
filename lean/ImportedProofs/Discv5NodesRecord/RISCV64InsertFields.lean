import ImportedProofs.Discv5NodesRecord.RISCV64EmitTrace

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

structure InsertFields (l : Layout) (p : Placement) (base : Address) (s c : Machine) (q : Request)
    (r : ENRDecode.CheckedRecord) : Prop where
  sp : CandidateInsert.RISCV64.stackPointer c = l.childSP
  ret : link c = sitePC base 125
  work : CandidateInsert.RISCV64.context c = l.workspace.base+8#64
  self : CandidateInsert.RISCV64.localId p c = l.selfId.base
  row : CandidateInsert.RISCV64.lookup c = l.lookup
  node : CandidateInsert.RISCV64.node c = l.view.base
  localNode : (reader p c).node l.selfId.base = (inputAt l (reader p s) q).table.localId
  incoming : (reader p c).node l.view.base = decodedId r
  keys : RowPublic l (reader p c) (reader p s)

private theorem insert_fields (valid : l.Valid)
    (init : Initial l (reader p s) q) (ready : Buffered d p base s u r 121)
    (frame : RoutingFrame l (reader p u) (reader p s))
    (prior : DataSame l (reader p (sendInsert l base u)) (reader p u))
    (keys : RowPublic l (reader p (sendInsert l base u)) (reader p s)) :
    InsertFields l p base s (sendInsert l base u) q r := by
  let c := sendInsert l base u
  obtain ⟨state,id⟩ := ((prior.row.routing valid).trans frame).table valid init
  have incoming := (prior.peer valid ready.peer).node
  have regs : c.regs.get? .x1 = some (sitePC base 125) ∧
      c.regs.get? .x10 = some l.workspace.base ∧ c.regs.get? .x11 = some l.lookup ∧
      c.regs.get? .x12 = some l.view.base ∧ c.regs.get? .x2 = u.regs.get? .x2 := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_⟩
    all_goals
      simp only [c,sendInsert,called]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals exact advance_value _ _ _ _ (by decide)
  obtain ⟨ret,work,row,node,sp⟩ := regs
  change InsertFields l p base s c q r
  refine ⟨?_,?_,?_,?_,?_,?_,id,incoming,keys⟩
  · simp [CandidateInsert.RISCV64.stackPointer,sp,ready.sp]
  · simp [link,ret]
  · simp [CandidateInsert.RISCV64.context,CandidateInsert.RISCV64.scratch,work]
  · simp only [CandidateInsert.RISCV64.localId,CandidateInsert.RISCV64.context,
      CandidateInsert.RISCV64.scratch,work,Option.getD_some]
    exact congrArg (fun addr => addr+72#64) state
  · simp [CandidateInsert.RISCV64.lookup,row]
  · simp [CandidateInsert.RISCV64.node,node]

theorem RecordRun.insert_fields {events : EmitFound.RISCV64.Transcript} {tr : List CandidateInsert.RISCV64.Access}
    (run : RecordRun d r g u y events tr)
    (valid : l.Valid) (slot : l.lookupIndex = some idx)
    (init : Initial l (reader p s) q) (before : Unchanged l (reader p u) (reader p s)) :
    ∃ c, CandidateInsert.RISCV64.Entry p c (childPC base .insert) ∧
      CandidateInsert.RISCV64.Completed (childPC base .insert) c y tr ∧ InsertFields l p base s c q r := by
  obtain ⟨_,b,_,_,_,_,kept,_,_,_,_,_,_,row,_,afterCount,frame,update,child,_,ins,_,_,prior,_⟩ := run
  have common := (frame.routing valid).trans ((kept.routing valid).trans before.routing)
  have inc := counted_before_insert valid init slot row update prior
  refine ⟨_,child,ins,Discv5.NodesRecord.RISCV64.insert_fields valid init afterCount common prior ?_⟩
  unfold RowPublic
  rw [inc]
  rfl

end Discv5.NodesRecord.RISCV64
