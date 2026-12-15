import ImportedProofs.Discv5OnAddNode.X86_64Admit
import Proofs.Discv5OnAddNodeX86_64Run
import Equal.Discv5NodeAddX86_64

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Grants continuation view tableLoan tableBase refreshLoan stateBase
  writeRegions Completed Nonvolatile)
open Discv5.ENRDecode (decompressKey verifySignature)
open Crypto.X86_64 (platformState)

set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {l : Layout} {g : Grants} {s b : Cpu} {r : ENRDecode.CheckedRecord}

theorem Admitted.route (call : Admitted l g s b r) (v : l.Valid) (h : HeaderEntry l s)
    (loan : ReturnLoad l s) :
    NodeAdd.X86_64.Entry g b r.record ∧
    ∃ u events t, Completed b u events ∧ events.length ≤ Target.x86_64.nodeSteps ∧
      NodeResult b u r.record (reference decompressKey verifySignature (view s) l.wire) ∧
      Replay s.rip (continuation s) u (finishTrace s) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧ t.mem = u.mem ∧
      t.regs.rax = u.regs.rax ∧ Nonvolatile s t ∧ platformState t = platformState s ∧
      (∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → ¬l.table.Contains a →
        ¬l.timer.Contains a → t.mem.read a = s.mem.read a) := by
  have ok : OnAddNode.selected decompressKey verifySignature l.wire = some r := call.selected
  refine ⟨node_entry v h.target call.site decompressor_law ok call.raw call.published,?_⟩
  obtain ⟨u,events,done,bound,sp,_,platform,running,frame,result⟩ :=
    node_run X86_64.discv5_node_add.equal v h.target call.site decompressor_law ok call.raw call.published
  rw [call.table.same_reference] at result
  have st : NodeAdd.X86_64.stack b = l.nodeStack := by
    rw [NodeAdd.X86_64.stack,call.site.spAt,Layout.nodeStack,h.target]; rfl
  have tab : tableBase b = l.table.base := by
    change stateBase b + 2096#64 = _
    rw [call.site.stateAt]; rfl
  have writes : writeRegions b = l.nodeWrites := by
    rw [writeRegions,st,tableLoan,tab,refreshLoan,call.site.stateAt]; rfl
  rw [writes] at frame
  have outside (a : Address) (k : ¬l.nodeStack.Contains a) (tbl : ¬l.table.Contains a)
      (timer : ¬l.timer.Contains a) : u.mem.read a = b.mem.read a := by
    apply frame
    intro reg hr
    simp only [Layout.nodeWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact k
    · exact tbl
    · exact timer
  have keep : Retained l s u := by
    refine ⟨fun a miss => ?_⟩
    have tbl (hit : l.table.Contains a) := miss.state ((Layout.table_inside v).2 a hit)
    have timer (hit : l.timer.Contains a) := miss.state ((Layout.timer_inside v).2 a hit)
    exact (outside a (miss.node v) tbl timer).trans (call.keep.cells a miss)
  have atSaved : u.regs.rsp = l.saved.base := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [sp,call.site.spAt,← eq]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨t,tail,pc,restore,live,mem,value,regs,machine⟩ :=
    resume_exit v h loan keep (done.2.trans call.ret) running atSaved
  refine ⟨u,events,t,done,bound,result,tail,pc,restore,live,mem,value,regs,
    (platform_of_node machine).trans ((platform_of_node platform).trans call.platform),?_⟩
  intro a work k tbl timer
  rw [mem]
  exact (outside a (fun hit => k ((Layout.node_inside v).2 a hit)) tbl timer).trans (call.outer a work k)

end Discv5.OnAddNode.X86_64
