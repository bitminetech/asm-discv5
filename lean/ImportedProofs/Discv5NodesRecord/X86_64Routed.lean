import ImportedProofs.Discv5NodesRecord.X86_64Insert
import ImportedProofs.Discv5OnAddNode.Provenance
import Proofs.Discv5NodesRecordX86_64Route
import Equal.Discv5NodeAddX86_64

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode.X86_64 (NodeSite NodeResult)
open Discv5.NodeAdd.X86_64 (tableLoan tableBase refreshLoan stateBase Completed
  Grants view writeRegions)

variable {code : Region} {original : NodeAdd.Table} {b : Cpu} {g : Grants}

set_option maxHeartbeats 2700000 in
theorem route_exit (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (text : l.ProtectedText code)
    (site : NodeSite (l.routing d.wire code) g b)
    (ok : selected decompressKey verifySignature d.wire = some r)
    (resident : Resident d r (reader b).byte)
    (same : OnAddNode.TableSame ((reader b).table l.workspace.base) original)
    (kept : Retained d s b)
    (ret : NodeAdd.X86_64.continuation b = sitePC s.rip 96)
    (platformBefore : Crypto.X86_64.platformState b = Crypto.X86_64.platformState s) :
    let q := l.routing d.wire code
    NodeAdd.X86_64.Entry g b r.record ∧
    ∃ u events t, Completed b u events ∧ events.length ≤ OnAddNode.Target.x86_64.nodeSteps ∧
      NodeResult b u r.record (NodeAdd.reference original (OnAddNode.routed d.wire r (accepted_key ok))) ∧
      Replay s.rip (continuation s) u (finishTrace s) t ∧ Restored s t ∧ t.mem = u.mem ∧
      Retained d s u ∧
      (∀ a, ¬q.nodeStack.Contains a → ¬q.table.Contains a → ¬q.timer.Contains a →
        u.mem.read a = b.mem.read a) := by
  intro q
  have geometry := Layout.routing_valid v (OnAddNode.valid_length ok).2 text
  have inside : q.nodeStack = OnAddNode.belowSP l.childSP l.target.nodeBytes := by
    dsimp only [q,OnAddNode.Layout.nodeStack]
    rw [Layout.routing_child]
    rfl
  have snapshot : OnAddNode.TableSame (view b) original := by
    change OnAddNode.TableSame ((reader b).table (b.regs.rdi)) original
    have work : b.regs.rdi = l.workspace.base := site.scratchAt
    rw [work]
    exact same
  obtain ⟨entry,u,events,done,bound,sp,_,platform,running,frame,result⟩ :=
    route_run X86_64.discv5_node_add.equal v h.target text site
      OnAddNode.decompressor_law ok resident.raw resident.pub snapshot
  have st : NodeAdd.X86_64.stack b = q.nodeStack := by
    rw [NodeAdd.X86_64.stack,site.spAt,OnAddNode.Layout.nodeStack,show q.target = .x86_64 from h.target]; rfl
  have tab : tableBase b = q.table.base := by
    change stateBase b + 2096#64 = _
    rw [site.stateAt]; rfl
  have writes : writeRegions b = q.nodeWrites := by
    rw [writeRegions,st,tableLoan,tab,refreshLoan,site.stateAt]; rfl
  rw [writes] at frame
  have outside (a : Address) (k : ¬q.nodeStack.Contains a) (tbl : ¬q.table.Contains a)
      (timer : ¬q.timer.Contains a) : u.mem.read a = b.mem.read a := by
    apply frame
    intro reg hr
    simp only [OnAddNode.Layout.nodeWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact k
    · exact tbl
    · exact timer
  have keep : Retained d s u := by
    refine ⟨fun a miss => ?_⟩
    have tbl (hit : q.table.Contains a) := miss.state ⟨(OnAddNode.Layout.table_inside geometry).2 a hit,.inr (.inl hit)⟩
    have timer (hit : q.timer.Contains a) := miss.state ⟨(OnAddNode.Layout.timer_inside geometry).2 a hit,.inl hit⟩
    have k : ¬q.nodeStack.Contains a := by rw [inside]; exact miss.node v
    exact (outside a k tbl timer).trans (kept.cells a miss)
  have atSaved : u.regs.rsp = l.saved.base := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [sp,site.spAt,Layout.routing_child,← eq]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨t,tail,pc,restore,live,mem,_,regs,machine⟩ :=
    resume_exit v h loan keep (done.2.trans ret) running atSaved
  exact ⟨entry,u,events,t,done,bound,result,tail,⟨pc,restore,live,regs,
    (platform_of_node machine).trans ((platform_of_node platform).trans platformBefore)⟩,mem,keep,outside⟩

end Discv5.NodesRecord.X86_64
