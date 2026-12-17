import ImportedProofs.Discv5NodesRecord.ARM64Insert
import ImportedProofs.Discv5OnAddNode.Provenance
import Proofs.Discv5NodesRecordARM64Route
import Equal.Discv5NodeAddARM64

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode.ARM64 (NodeSite NodeResult)
open Discv5.NodeAdd.ARM64 (tableLoan tableBase refreshLoan stateBase Completed
  view stack CheckedChildren)

private theorem node_children : CheckedChildren :=
  ⟨ARM64.discv5_enr_endpoint.equal, ARM64.discv5_equal.equal,
    ARM64.discv5_node_find.equal, ARM64.discv5_ip_fits.equal,
    ARM64.discv5_bucket.equal, ARM64.discv5_node_count.equal,
    ARM64.discv5_zero.equal, ARM64.discv5_copy.equal⟩

variable {code : Region} {original : NodeAdd.Table} {b : State}

set_option maxHeartbeats 2700000 in
theorem route_exit (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (text : l.ProtectedText code)
    (site : NodeSite (l.routing d.wire code) b)
    (ok : selected decompressKey verifySignature d.wire = some r)
    (resident : Resident d r (reader b).byte)
    (same : OnAddNode.TableSame ((reader b).table l.workspace.base) original)
    (kept : Retained l s b)
    (ret : NodeAdd.ARM64.continuation b = sitePC s.pc 112)
    (platformBefore : NodeFind.ARM64.keptMachine b = NodeFind.ARM64.keptMachine s)
    (fixedBefore : b.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)) :
    let q := l.routing d.wire code
    NodeAdd.ARM64.Entry b r.record ∧
    ∃ u events t, Completed b u events ∧ events.length ≤ OnAddNode.Target.arm64.nodeSteps ∧
      NodeResult b u r.record (NodeAdd.reference original (OnAddNode.routed d.wire r (accepted_key ok))) ∧
      Replay s.pc (continuation s) u (finishTrace s) t ∧ Restored s t ∧ t.mem = u.mem ∧
      Retained l s u ∧
      (∀ a, ¬q.nodeStack.Contains a → ¬q.table.Contains a → ¬q.timer.Contains a →
        u.mem.cells a = b.mem.cells a) ∧
      (∀ a, u.mem.perm a = s.mem.perm a) := by
  intro q
  have geometry := Layout.routing_valid v (OnAddNode.valid_length ok).2 text
  have inside : q.nodeStack = OnAddNode.belowSP l.childSP l.target.nodeBytes := by
    dsimp only [q,OnAddNode.Layout.nodeStack]
    rw [Layout.routing_child]
    rfl
  have snapshot : OnAddNode.TableSame (view b) original := by
    change OnAddNode.TableSame ((reader b).table (b.readReg64 .x0)) original
    have work : b.readReg64 .x0 = l.workspace.base := site.scratchAt
    rw [work]
    exact same
  obtain ⟨entry,u,events,done,bound,sp,running,platform,x18,_,frame,perm,result⟩ :=
    route_run ARM64.discv5_node_add.equal node_children v h.target text site
      OnAddNode.decompressor_law ok resident.raw resident.pub snapshot
  have st : stack b = q.nodeStack := by rw [stack,site.spAt,OnAddNode.Layout.nodeStack,show q.target = .arm64 from h.target]; rfl
  have tab : tableBase b = q.table.base := by
    change stateBase b + 2096#64 = _
    rw [site.stateAt]; rfl
  rw [st,tableLoan,tab,refreshLoan,site.stateAt] at frame
  have grants (a : Address) := (perm a).trans (kept.perm a)
  have keep : Retained l s u := by
    refine ⟨fun a miss => ?_,grants⟩
    have tbl (hit : q.table.Contains a) := miss.state ⟨(OnAddNode.Layout.table_inside geometry).2 a hit,.inr (.inl hit)⟩
    have timer (hit : q.timer.Contains a) := miss.state ⟨(OnAddNode.Layout.timer_inside geometry).2 a hit,.inl hit⟩
    have k : ¬q.nodeStack.Contains a := by rw [inside]; exact miss.node v
    exact (frame a k tbl timer).trans (kept.cells a miss)
  obtain ⟨t,tail,pc,restore,live,mem,_,regs,fixed,machine⟩ :=
    resume_exit v h loan keep (done.2.1.trans ret) running
      (sp.trans (site.spAt.trans (Layout.routing_child _ _ _)))
  exact ⟨entry,u,events,t,done,bound,result,tail,⟨pc,restore,live,regs,
    fixed.trans (x18.trans fixedBefore),machine.trans (platform.trans platformBefore)⟩,mem,keep,frame,grants⟩

end Discv5.NodesRecord.ARM64
