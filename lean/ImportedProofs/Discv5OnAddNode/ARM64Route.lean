import ImportedProofs.Discv5OnAddNode.ARM64Admit
import Proofs.Discv5OnAddNodeARM64Run
import Equal.Discv5NodeAddARM64

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (continuation)
open Discv5.NodeAdd.ARM64 (view stack tableLoan tableBase refreshLoan stateBase CheckedChildren Completed)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

private theorem node_children : CheckedChildren :=
  ⟨ARM64.discv5_enr_endpoint.equal, ARM64.discv5_equal.equal,
    ARM64.discv5_node_find.equal, ARM64.discv5_ip_fits.equal,
    ARM64.discv5_bucket.equal, ARM64.discv5_node_count.equal,
    ARM64.discv5_zero.equal, ARM64.discv5_copy.equal⟩

variable {l : Layout} {s b : State} {r : ENRDecode.CheckedRecord}

/-- The call commits exactly the routing decision determined before the wrapper
    touched its workspace. The epilogue does not modify the published bytes. -/
theorem Admitted.route (call : Admitted l s b r) (v : l.Valid) (h : HeaderEntry l s)
    (loan : ReturnLoad l s) :
    NodeAdd.ARM64.Entry b r.record ∧
    ∃ u events t, Completed b u events ∧ events.length ≤ Target.arm64.nodeSteps ∧
      NodeResult b u r.record (reference decompressKey verifySignature (view s) l.wire) ∧
      Replay s.pc (continuation s) u (finishTrace s) t ∧
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ t.mem = u.mem ∧
      t.readReg64 .x0 = u.readReg64 .x0 ∧
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 → t.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s ∧
      (∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → ¬l.table.Contains a →
        ¬l.timer.Contains a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a) := by
  have ok : OnAddNode.selected decompressKey verifySignature l.wire = some r := call.selected
  refine ⟨node_entry v h.target call.site decompressor_law ok call.raw call.published,?_⟩
  obtain ⟨u,events,done,bound,sp,running,platform,x18,_,frame,perm,result⟩ :=
    node_run ARM64.discv5_node_add.equal node_children v h.target call.site decompressor_law ok call.raw call.published
  rw [call.table.same_reference] at result
  have st : stack b = l.nodeStack := by rw [stack,call.site.spAt,Layout.nodeStack,h.target]; rfl
  have tab : tableBase b = l.table.base := by
    change stateBase b + 2096#64 = _
    rw [call.site.stateAt]; rfl
  rw [st,tableLoan,tab,refreshLoan,call.site.stateAt] at frame
  have grants (a : Address) := (perm a).trans (call.keep.perm a)
  have keep : Retained l s u := by
    refine ⟨fun a outside => ?_,grants⟩
    have tbl (hit : l.table.Contains a) := outside.state ((Layout.table_inside v).2 a hit)
    have timer (hit : l.timer.Contains a) := outside.state ((Layout.timer_inside v).2 a hit)
    exact (frame a (outside.node v) tbl timer).trans (call.keep.cells a outside)
  obtain ⟨t,tail,pc,restore,live,mem,value,regs,fixed,machine⟩ :=
    resume_exit v h loan keep (done.2.1.trans call.ret) running (sp.trans call.site.spAt)
  refine ⟨u,events,t,done,bound,result,tail,pc,restore,live,mem,value,regs,
    fixed.trans (x18.trans call.x18),machine.trans (platform.trans call.platform),?_,by rw [mem]; exact grants⟩
  intro a work k tbl timer
  rw [mem]
  exact (frame a (fun hit => k ((Layout.node_inside v).2 a hit)) tbl timer).trans (call.outer a work k)

end Discv5.OnAddNode.ARM64
