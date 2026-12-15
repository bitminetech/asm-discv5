import ImportedProofs.Discv5OnAddNode.RISCV64Admit
import Proofs.Discv5OnAddNodeRISCV64Run
import Equal.Discv5NodeAddRISCV64

namespace Discv5.OnAddNode.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64 (tableView stack stackPointer tableLoan tableBase refreshLoan stateBase
  writeRegions Completed)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {p : Placement} {base : Address} {s b : Machine} {r : ENRDecode.CheckedRecord}

theorem Admitted.route (call : Admitted l p base s b r) (v : l.Valid) (h : HeaderEntry l p s base)
    (loan : ReturnLoad l p base s) :
    NodeAdd.RISCV64.Entry p b (childPC base .addNode) r.record ∧
    ∃ u events t, Completed (childPC base .addNode) b u events ∧ events.length ≤ Target.riscv64.nodeSteps ∧
      NodeResult p b u r.record (reference decompressKey verifySignature (tableView p s) l.wire) ∧
      BodyReplay base (link s) u (exitTrace s base) t ∧
      Live p s t ∧ t.mem = u.mem ∧ t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = u.regs.get? .x10 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      (∀ a : Address, Away l p a →
        (∀ b, a = p.physical b → ¬l.table.Contains b ∧ ¬l.timer.Contains b) →
        t.mem[a.toNat]? = s.mem[a.toNat]?) := by
  have ok : OnAddNode.selected decompressKey verifySignature l.wire = some r := call.selected
  refine ⟨node_entry v h.target call.site decompressor_law ok call.raw call.published,?_⟩
  obtain ⟨u,events,done,bound,sp,_,frame,result⟩ :=
    node_run RISCV64.discv5_node_add.equal v h.target call.site decompressor_law ok call.raw call.published
  rw [call.table.same_reference] at result
  have st : stack b = l.nodeStack := by
    rw [stack,show stackPointer b = l.childSP by simp [stackPointer,call.site.x2],Layout.nodeStack,h.target]; rfl
  have tab : tableBase p b = l.table.base := by
    change stateBase p b + 2096#64 = _
    rw [call.site.stateAt]; rfl
  have writes : writeRegions p b = l.nodeWrites := by
    rw [writeRegions,st,tableLoan,tab,refreshLoan,call.site.stateAt]; rfl
  have outside (a : Address) (miss : ∀ addr, a = p.physical addr →
      ¬l.nodeStack.Contains addr ∧ ¬l.table.Contains addr ∧ ¬l.timer.Contains addr) :
      u.mem[a.toNat]? = b.mem[a.toNat]? := by
    apply frame.2
    rintro ⟨addr,⟨reg,hr,hit⟩,eq⟩
    rw [writes] at hr
    obtain ⟨k,tbl,timer⟩ := miss addr eq.symm
    simp only [Layout.nodeWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact k hit
    · exact tbl hit
    · exact timer hit
  have keep : Retained l p base s u := by
    refine ⟨fun a exclusion => (outside a ?_).trans (call.keep.cells a exclusion)⟩
    intro addr eq
    have miss := exclusion addr eq
    exact ⟨miss.node v,fun hit => miss.state ((Layout.table_inside v).2 addr hit),
      fun hit => miss.state ((Layout.timer_inside v).2 addr hit)⟩
  have live : Live p s u := ⟨call.live.1.trans frame.1.1,call.live.2.trans frame.1.2⟩
  have back := done.2.trans (congrArg some call.ret)
  obtain ⟨t,tail,after,mem,pc,value,restore,regs⟩ :=
    resume_exit h loan keep back live (sp.trans call.site.x2)
  refine ⟨u,events,t,done,bound,result,tail,after,mem,pc,value,restore,regs,?_⟩
  intro a away miss
  rw [mem]
  exact (outside a (fun addr eq => ⟨fun hit => (away addr eq).2 ((Layout.node_inside v).2 addr hit),
    miss addr eq⟩)).trans (call.outer a away)

end Discv5.OnAddNode.RISCV64
