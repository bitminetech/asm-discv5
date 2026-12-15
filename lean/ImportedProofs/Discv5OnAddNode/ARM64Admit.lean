import ImportedProofs.Discv5OnAddNode.ARM64Reject
import Proofs.Discv5OnAddNodeARM64NodeLoad

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (continuation stack)
open Discv5.NodeAdd.ARM64 (view recordBase enrBase)

set_option maxRecDepth 15000
set_option maxHeartbeats 1600000

structure Admitted (l : Layout) (s t : State) (r : ENRDecode.CheckedRecord) : Prop where
  selected : accepted l.wire = some r
  site : NodeSite l t
  raw : RecordAt (atBase t.mem (recordBase t)) l.wire
  published : Published (atBase t.mem (enrBase t)) r
  table : TableSame (view t) (view s)
  pc : t.pc = childPC s.pc .addNode
  ret : NodeAdd.ARM64.continuation t = sitePC s.pc 37
  keep : Retained l s t
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  platform : NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s
  outer : ∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.cells a = s.mem.cells a

variable {l : Layout} {s u : State}

theorem admit (post : DecodeResume l s u) (v : l.Valid) (h : HeaderEntry l s)
    (loan : ReturnLoad l s) (load : NodeLoad l s) (zero : u.readReg64 .x0 = 0#64) :
    ∃ r t, Replay s.pc (continuation s) u (selectTrace s.pc ++ nodeTrace s.pc) t ∧
      Admitted l s t r := by
  obtain ⟨r,ok,pub⟩ := post.result.admit zero
  obtain ⟨path,cursor⟩ := post.branch v h loan
  rw [statusTarget,if_pos zero] at cursor
  have call := send_node (l := l) h.save cursor post.work post.record
  let t := sendNode l s.pc (tested s.pc u)
  have mem : t.mem = u.mem := rfl
  have unchanged (a : Address) (hit : l.context.Contains a ∨ l.stateRegion.Contains a) :
      t.mem.read8 a = s.mem.read8 a := by
    obtain ⟨w,d,o,k⟩ := protected_inputs v hit
    have miss : ¬(stack s).Contains a := by
      rw [saved_region h]
      exact fun x => k ((Layout.stack_partition v).1.2 a x)
    have eq := (post.frame a w d o (fun x => k ((Layout.stack_partition v).2.2.1.2 a x))).trans
      (spilled_cells h.save miss)
    rw [mem,Memory.read8,Memory.read8,eq]
  obtain ⟨site,table⟩ := load.at_call (t := t) v h post.live rfl rfl rfl rfl post.sp rfl
    post.perm post.eager (post.outer v h) unchanged
  refine ⟨r,t,path.append call,ok,site,?_,?_,table,rfl,rfl,⟨(post.retained v).cells,post.perm⟩,
    post.x18,post.platform,post.outer v h⟩
  · rw [site.recordAt,mem]
    exact post.bytes
  · rw [site.outputAt,mem]
    exact pub

end Discv5.OnAddNode.ARM64
