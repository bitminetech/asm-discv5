import ImportedProofs.Discv5OnHandshake.ARM64AddSite
import ImportedProofs.Discv5OnHandshake.AddFrame

namespace Discv5.OnAddNode.Handshake.ARM64
open Discv5.Baseline
open Arm64
open Discv5.OnAddNode.ARM64 (subgrant)
open Discv5.NodeAdd.ARM64

open Discv5.OnHandshake (Pointers route route_valid route_sp EmbeddedAt field publication)
open Discv5.OnHandshake.ARM64 (AtChild Arguments actual Resume Back)
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.OnAddNode.ARM64 (NodeResult atBase)

set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {base : Address} {l : SendMessage.Layout} {msg : SendMessage.Input}
  {q : Pointers} {i : OnHandshake.Input} {s : State}
  {r : ENRDecode.CheckedRecord}

open OnHandshake (AddFrame nodeTable refresh selected_record)
open OnMessagePacket (Retained retained_outside callSP childArea)

private theorem nested : CheckedChildren :=
  ⟨ARM64.discv5_enr_endpoint.equal, ARM64.discv5_equal.equal,
    ARM64.discv5_node_find.equal, ARM64.discv5_ip_fits.equal,
    ARM64.discv5_bucket.equal, ARM64.discv5_node_count.equal,
    ARM64.discv5_zero.equal, ARM64.discv5_copy.equal⟩

theorem add_run (v : l.Valid msg) (arch : l.isa = .arm64) (call : AtChild base l q .add s)
    (work : q.work = l.scratch.base) (ptr : s.mem.read64 (l.scratch.base+8) = l.state)
    (host : AddHost (route l i) s)
    (table : TableSame (view s) i.table)
    (p4 : i.table.policy.ipv4Prefix.toNat ≤ 32) (p6 : i.table.policy.ipv6Prefix.toNat ≤ 128)
    (dec : OnHandshake.Decoded i) (good : ENRDecode.reference 10240 i.record = .checked r)
    (size : r.publicKey.size = 33) (input : EmbeddedAt l i s.mem)
    (published : Published (field s.mem (publication l).base) r) :
    NodeAdd.ARM64.Entry s r.record ∧
    ∃ t events, Completed s t events ∧ events.length ≤ Target.arm64.nodeSteps ∧
      Resume base l q .add t ∧ fixedRegs t = fixedRegs s ∧
      NodeResult s t r.record (NodeAdd.reference i.table (routed i.record r size)) ∧
      AddFrame l s.mem t.mem := by
  have valid := route_valid v i
  have target : (route l i).target = .arm64 := by simp [OnHandshake.route,OnHandshake.routeTarget,arch]
  have site := add_site call work ptr host table p4 p6
  have ok := selected_record dec good
  have raw : RecordAt (atBase s.mem (recordBase s)) i.record := by
    rw [site.recordAt]
    exact embedded_record input
  have pub : Published (atBase s.mem (enrBase s)) r := by
    rw [site.outputAt]
    exact published
  have entry := node_entry valid target site decompressor_law ok raw pub
  obtain ⟨t,events,done,bound,sp,live,platform,x18,regs,frame,_,result⟩ :=
    node_run _root_.ARM64.discv5_node_add.equal nested valid target site decompressor_law ok raw pub
  change NodeResult s t r.record (OnAddNode.reference _ _ _ i.record) at result
  rw [table.same_reference] at result
  simp only [OnAddNode.reference,ok,dif_pos size] at result
  have abi : Back s t := ⟨done.2.1,sp,live,
    regs 28 (by decide) (by decide),regs 21 (by decide) (by decide),
    regs 19 (by decide) (by decide),regs 20 (by decide) (by decide),
    regs 23 (by decide) (by decide),regs 22 (by decide) (by decide)⟩
  have fixed := PacketEncode.ARM64.platform_of_kept platform x18
  refine ⟨entry,t,events,done,bound,abi.resume arch call,fixed,result,?_⟩
  have st : stack s = ⟨(callSP l) - 224#64,224⟩ := by
    rw [stack,call.sp]
  have tbl : tableBase s = (nodeTable l).base := by
    change stateBase s + 2096#64 = _
    rw [site.stateAt]; rfl
  intro a h nodes timer
  have outside : ¬(stack s).Contains a := by
    rw [st]
    exact retained_outside (depth := 224) v (by decide) rfl h
  have noTable : ¬(tableLoan s).Contains a := by rw [tableLoan,tbl]; exact nodes
  have noTimer : ¬(refreshLoan s).Contains a := by rw [refreshLoan,site.stateAt]; exact timer
  exact Crypto.ARM64.Imported.read8_of_cell a (frame a outside noTable noTimer)

end Discv5.OnAddNode.Handshake.ARM64
