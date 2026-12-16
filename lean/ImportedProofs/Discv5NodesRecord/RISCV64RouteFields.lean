import ImportedProofs.Discv5NodesRecord.RISCV64LookupTrace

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


open Discv5.OnAddNode.RISCV64 (atBase)
open Discv5.NodeAdd.RISCV64 (enrBase recordBase scratchBase stateBase)
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

structure RouteFields {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s t : Machine)
    (r : ENRDecode.CheckedRecord) : Prop where
  selected : OnAddNode.selected decompressKey verifySignature d.wire = some r
  ret : NodeAdd.RISCV64.continuation t = sitePC base 133
  spAt : NodeAdd.RISCV64.stackPointer t = l.childSP
  scratchAt : scratchBase t = l.workspace.base
  outputAt : enrBase t = l.output.base
  recordAt : recordBase t = l.record.base
  stateAt : stateBase p t = l.state
  table : OnAddNode.TableSame (NodeAdd.RISCV64.tableView p t) ((reader p s).table l.workspace.base)
  raw : OnAddNode.RecordAt (atBase (view p t) (recordBase t)) d.wire
  published : OnAddNode.Published (atBase (view p t) (enrBase t)) r

theorem Buffered.route_fields (ready : Buffered d p base s u r 125)
    (v : l.Valid) (init : Initial l (reader p s) q)
    (frame : RoutingFrame l (reader p u) (reader p s)) :
    RouteFields d p base s (sendAdd l base u) r := by
  let c := sendAdd l base u
  obtain ⟨state,same⟩ := table_preserved (m := reader p u) (n := reader p s) v frame init.ptr
  have regs : c.regs.get? .x1 = some (sitePC base 133) ∧
      c.regs.get? .x10 = some l.workspace.base ∧ c.regs.get? .x11 = some l.output.base ∧
      c.regs.get? .x12 = some l.record.base ∧ c.regs.get? .x2 = u.regs.get? .x2 := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_⟩
    all_goals
      simp only [c,sendAdd,called]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals exact advance_value _ _ _ _ (by decide)
  obtain ⟨ret,work,out,record,sp⟩ := regs
  change RouteFields d p base s c r
  have data : recordBase c = l.record.base := by simp [recordBase,record]
  have output : enrBase c = l.output.base := by simp [enrBase,out]
  refine ⟨ready.ok,?_,?_,?_,output,data,?_,?_,?_,?_⟩
  · simp [NodeAdd.RISCV64.continuation,ret]
  · simp [NodeAdd.RISCV64.stackPointer,sp,ready.sp]
  · simp [scratchBase,work]
  · change (reader p c).word (((c.regs.get? .x10).getD 0)+8#64) = _
    rw [work,Option.getD_some]
    exact state
  · change OnAddNode.TableSame ((reader p c).table ((c.regs.get? .x10).getD 0)) _
    rw [work,Option.getD_some]
    exact same
  · rw [data]
    exact ready.resident.raw
  · rw [output]
    exact ready.resident.pub

end Discv5.NodesRecord.RISCV64
