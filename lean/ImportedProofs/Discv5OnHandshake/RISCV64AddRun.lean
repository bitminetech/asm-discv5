import ImportedProofs.Discv5OnHandshake.RISCV64AddSite
import ImportedProofs.Discv5OnHandshake.AddFrame

noncomputable section

namespace Discv5.OnAddNode.Handshake.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64

open Discv5.OnHandshake (Pointers route route_valid route_sp EmbeddedAt field publication)
open Discv5.OnHandshake.RISCV64 (AtChild Arguments actual Resume Back)
open Discv5.PacketEncode.RISCV64 (fixedRegs ramView view_word)
open Discv5.OnAddNode.RISCV64 (NodeResult atBase)

set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {base : Address} {l : SendMessage.Layout} {msg : SendMessage.Input}
  {q : Pointers} {i : OnHandshake.Input} {s : Machine} {p : Placement}
  {r : ENRDecode.CheckedRecord}

open OnHandshake (AddFrame nodeTable refresh selected_record)
open OnMessagePacket (Retained retained_outside callSP childArea)
open Bucket.RISCV64 (stackPointer)

theorem add_run (v : l.Valid msg) (arch : l.isa = .riscv64) (call : AtChild base l q .add s)
    (work : q.work = l.scratch.base) (ptr : (ramView p s).read64 (l.scratch.base+8) = l.state)
    (host : AddHost (route l i) p s (OnHandshake.RISCV64.childPC base (OnHandshake.RISCV64.targetChild .add)))
    (table : TableSame (tableView p s) i.table)
    (p4 : i.table.policy.ipv4Prefix.toNat ≤ 32) (p6 : i.table.policy.ipv6Prefix.toNat ≤ 128)
    (dec : OnHandshake.Decoded i) (good : ENRDecode.reference 10240 i.record = .checked r)
    (size : r.publicKey.size = 33) (input : EmbeddedAt l i (ramView p s))
    (published : Published (field (ramView p s) (publication l).base) r)
    (aliasFree : ∀ a b, Retained l a → l.stack.Contains b ∨ l.stateArea.Contains b →
      p.physical a = p.physical b → a = b) :
    NodeAdd.RISCV64.Entry p s (OnHandshake.RISCV64.childPC base (OnHandshake.RISCV64.targetChild .add)) r.record ∧
    ∃ t events, Completed (OnHandshake.RISCV64.childPC base (OnHandshake.RISCV64.targetChild .add)) s t events ∧ events.length ≤ Target.riscv64.nodeSteps ∧
      Resume base l q .add t ∧ fixedRegs t = fixedRegs s ∧
      NodeResult p s t r.record (NodeAdd.reference i.table (routed i.record r size)) ∧
      AddFrame l (ramView p s) (ramView p t) := by
  have valid := route_valid v i
  have target : (route l i).target = .riscv64 := by simp [route,OnHandshake.routeTarget,arch]
  have site := add_site call work ptr host table p4 p6
  have ok := selected_record dec good
  have raw : RecordAt (atBase (view p s) (recordBase s)) i.record := by
    rw [recordBase,site.x12,Option.getD_some]
    exact embedded_record input
  have pub : Published (atBase (view p s) (enrBase s)) r := by
    rw [enrBase,site.x11,Option.getD_some]
    exact published
  have entry := node_entry valid target site decompressor_law ok raw pub
  obtain ⟨t,events,done,bound,sp,regs,frame,result⟩ :=
    node_run _root_.RISCV64.discv5_node_add.equal valid target site decompressor_law ok raw pub
  change NodeResult p s t r.record (OnAddNode.reference _ _ _ i.record) at result
  rw [table.same_reference] at result
  simp only [OnAddNode.reference,ok,dif_pos size] at result
  have abi : Back s t := ⟨done.2.trans site.linkReg.symm,sp,regs 11 (by decide),
    regs 4 (by decide),regs 2 (by decide),regs 3 (by decide),regs 6 (by decide),regs 5 (by decide)⟩
  have fixed : fixedRegs t = fixedRegs s :=
    Prod.ext (frame.1.1.registers .x3 rfl) (frame.1.1.registers .x4 rfl)
  refine ⟨entry,t,events,done,bound,abi.resume arch call,fixed,result,?_⟩
  have st : stack s = ⟨(callSP l) - 256#64,256⟩ := by
    rw [stack,NodeAdd.RISCV64.stackPointer,call.sp,Option.getD_some]
  have tbl : tableBase p s = (nodeTable l).base := by
    change stateBase p s + 2096#64 = _
    rw [site.stateAt]; rfl
  intro a h nodes timer
  have outside : ¬(stack s).Contains a := by
    rw [st]
    exact retained_outside (depth := 256) v (by decide) rfl h
  have noTable : ¬(tableLoan p s).Contains a := by rw [tableLoan,tbl]; exact nodes
  have noTimer : ¬(refreshLoan p s).Contains a := by rw [refreshLoan,site.stateAt]; exact timer
  refine congrArg (fun z : Option (BitVec 8) => z.getD 0) (frame.2 (p.physical a) ?_)
  rintro ⟨b,⟨reg,hr,hit⟩,eq⟩
  have inside : l.stack.Contains b ∨ l.stateArea.Contains b := by
    simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · rw [st] at hit
      exact .inl ((OnMessagePacket.local_slice (depth := 256) v (by decide) rfl).2.2 b hit)
    · rw [tableLoan,tbl] at hit
      exact .inr ((OnHandshake.node_area v).2 b hit)
    · rw [refreshLoan,site.stateAt] at hit
      exact .inr ((OnHandshake.refresh_inside v).2 b hit)
  have same := aliasFree a b h inside eq.symm
  subst b
  simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact outside hit
  · exact noTable hit
  · exact noTimer hit

end Discv5.OnAddNode.Handshake.RISCV64
