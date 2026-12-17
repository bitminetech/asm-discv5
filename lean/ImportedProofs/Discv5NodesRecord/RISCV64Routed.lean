import ImportedProofs.Discv5NodesRecord.RISCV64Insert
import ImportedProofs.Discv5OnAddNode.Provenance
import Proofs.Discv5NodesRecordRISCV64Route
import Equal.Discv5NodeAddRISCV64

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode.RISCV64 (NodeSite NodeResult)
open Discv5.NodeAdd.RISCV64 (tableLoan tableBase refreshLoan stateBase Completed
  tableView stack stackPointer writeRegions)

variable {code : Region} {original : NodeAdd.Table} {b : Machine}

set_option maxHeartbeats 2700000 in
theorem route_exit (v : l.Valid) (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (text : l.ProtectedText code)
    (site : NodeSite (l.routing d.wire code) p b (childPC base .addNode))
    (ok : selected decompressKey verifySignature d.wire = some r)
    (resident : Resident d r (reader p b).byte)
    (same : OnAddNode.TableSame ((reader p b).table l.workspace.base) original)
    (kept : Retained l p base s b)
    (ret : NodeAdd.RISCV64.continuation b = sitePC base 133)
    (liveBefore : Live p s b) :
    let q := l.routing d.wire code
    NodeAdd.RISCV64.Entry p b (childPC base .addNode) r.record ∧
    ∃ u events t, Completed (childPC base .addNode) b u events ∧ events.length ≤ OnAddNode.Target.riscv64.nodeSteps ∧
      NodeResult p b u r.record (NodeAdd.reference original (OnAddNode.routed d.wire r (accepted_key ok))) ∧
      BodyReplay base (link s) u (exitTrace s base) t ∧ Restored p s t ∧ t.mem = u.mem ∧
      Retained l p base s u ∧
      (∀ a : Address, (∀ addr, a = p.physical addr →
        ¬q.nodeStack.Contains addr ∧ ¬q.table.Contains addr ∧ ¬q.timer.Contains addr) →
        u.mem[a.toNat]? = b.mem[a.toNat]?) := by
  intro q
  have geometry := Layout.routing_valid v (OnAddNode.valid_length ok).2 text
  have inside : q.nodeStack = OnAddNode.belowSP l.childSP l.target.nodeBytes := by
    dsimp only [q,OnAddNode.Layout.nodeStack]
    rw [Layout.routing_child]
    rfl
  have snapshot : OnAddNode.TableSame (tableView p b) original := by
    change OnAddNode.TableSame ((reader p b).table ((b.regs.get? .x10).getD 0)) original
    rw [site.x10,Option.getD_some]
    exact same
  obtain ⟨entry,u,events,done,bound,sp,_,frame,result⟩ :=
    route_run RISCV64.discv5_node_add.equal v h.target text site
      OnAddNode.decompressor_law ok resident.raw resident.pub snapshot
  have st : stack b = q.nodeStack := by
    rw [stack,show stackPointer b = q.childSP by simp [stackPointer,site.x2,q],OnAddNode.Layout.nodeStack,show q.target = .riscv64 from h.target]; rfl
  have tab : tableBase p b = q.table.base := by
    change stateBase p b + 2096#64 = _
    rw [site.stateAt]; rfl
  have writes : writeRegions p b = q.nodeWrites := by
    rw [writeRegions,st,tableLoan,tab,refreshLoan,site.stateAt]; rfl
  have outside (a : Address) (miss : ∀ addr, a = p.physical addr →
      ¬q.nodeStack.Contains addr ∧ ¬q.table.Contains addr ∧ ¬q.timer.Contains addr) :
      u.mem[a.toNat]? = b.mem[a.toNat]? := by
    apply frame.2
    rintro ⟨addr,⟨reg,hr,hit⟩,eq⟩
    rw [writes] at hr
    obtain ⟨k,tbl,timer⟩ := miss addr eq.symm
    simp only [OnAddNode.Layout.nodeWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact k hit
    · exact tbl hit
    · exact timer hit
  have keep : Retained l p base s u := by
    refine ⟨fun a exclusion => (outside a ?_).trans (kept.cells a exclusion)⟩
    intro addr eq
    have miss := exclusion addr eq
    rw [inside]
    exact ⟨miss.node v,fun hit => miss.state ⟨(OnAddNode.Layout.table_inside geometry).2 addr hit,.inr (.inl hit)⟩,
      fun hit => miss.state ⟨(OnAddNode.Layout.timer_inside geometry).2 addr hit,.inl hit⟩⟩
  have live : Live p s u := ⟨liveBefore.1.trans frame.1.1,liveBefore.2.trans frame.1.2⟩
  have back := done.2.trans (congrArg some ret)
  have sp0 := site.x2
  rw [Layout.routing_child] at sp0
  obtain ⟨t,tail,after,mem,pc,_,restore,regs⟩ :=
    resume_exit h loan keep back live (sp.trans sp0)
  exact ⟨entry,u,events,t,done,bound,result,tail,⟨after,pc,restore,regs⟩,mem,keep,outside⟩

end Discv5.NodesRecord.RISCV64
