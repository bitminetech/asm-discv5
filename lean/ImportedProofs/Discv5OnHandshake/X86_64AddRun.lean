import ImportedProofs.Discv5OnHandshake.X86_64AddSite
import ImportedProofs.Discv5OnHandshake.AddFrame

namespace Discv5.OnAddNode.Handshake.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64

open Discv5.OnHandshake (Pointers route route_valid route_sp EmbeddedAt field publication)
open Discv5.OnHandshake.X86_64 (AtChild Arguments actual Resume Back)
open Discv5.PacketEncode.X86_64 (fixedRegs)
open Discv5.OnAddNode.X86_64 (NodeResult atBase)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {base : Address} {l : SendMessage.Layout} {msg : SendMessage.Input}
  {q : Pointers} {i : OnHandshake.Input} {s : Cpu} {g : Grants}
  {r : ENRDecode.CheckedRecord}

open OnHandshake (AddFrame nodeTable refresh selected_record)
open OnMessagePacket (Retained retained_outside callSP childArea)

theorem add_run (v : l.Valid msg) (arch : l.isa = .x86_64) (call : AtChild base l q .add s)
    (work : q.work = l.scratch.base) (ptr : (byteView s.mem).read64 (l.scratch.base+8) = l.state)
    (host : AddHost (route l i) g s)
    (table : TableSame (view s) i.table)
    (p4 : i.table.policy.ipv4Prefix.toNat ≤ 32) (p6 : i.table.policy.ipv6Prefix.toNat ≤ 128)
    (dec : OnHandshake.Decoded i) (good : ENRDecode.reference 10240 i.record = .checked r)
    (size : r.publicKey.size = 33) (input : EmbeddedAt l i (byteView s.mem))
    (published : Published (field (byteView s.mem) (publication l).base) r) :
    NodeAdd.X86_64.Entry g s r.record ∧
    ∃ t events, Completed s t events ∧ events.length ≤ Target.x86_64.nodeSteps ∧
      Resume base l q .add t ∧ fixedRegs t = fixedRegs s ∧
      NodeResult s t r.record (NodeAdd.reference i.table (routed i.record r size)) ∧
      AddFrame l (byteView s.mem) (byteView t.mem) := by
  have valid := route_valid v i
  have target : (route l i).target = .x86_64 := by simp [route,OnHandshake.routeTarget,arch]
  have site := add_site call work ptr host table p4 p6
  have ok := selected_record dec good
  have raw : RecordAt (atBase s.mem (recordBase s)) i.record := by
    rw [site.recordAt]
    exact embedded_record input
  have pub : Published (atBase s.mem (enrBase s)) r := by
    rw [site.outputAt]
    exact published
  have entry := node_entry valid target site decompressor_law ok raw pub
  obtain ⟨t,events,done,bound,sp,regs,platform,live,frame,result⟩ :=
    node_run _root_.X86_64.discv5_node_add.equal valid target site decompressor_law ok raw pub
  change NodeResult s t r.record (OnAddNode.reference _ _ _ i.record) at result
  rw [table.same_reference] at result
  simp only [OnAddNode.reference,ok,dif_pos size] at result
  obtain ⟨bx,bp,r12,r13,r14,r15⟩ := regs
  have abi : Back s t := ⟨done.2,sp,live,r15,r12,bx,bp,r14,r13⟩
  have fixed := PacketEncode.X86_64.platform_of_kept platform
  refine ⟨entry,t,events,done,bound,abi.resume arch call,fixed,result,?_⟩
  have st : stack s = ⟨(callSP l) - 192#64,192⟩ := by
    rw [stack,call.sp]
  have tbl : tableBase s = (nodeTable l).base := by
    change stateBase s + 2096#64 = _
    rw [site.stateAt]; rfl
  intro a h nodes timer
  have outside : ¬(stack s).Contains a := by
    rw [st]
    exact retained_outside (depth := 192) v (by decide) rfl h
  have noTable : ¬(tableLoan s).Contains a := by rw [tableLoan,tbl]; exact nodes
  have noTimer : ¬(refreshLoan s).Contains a := by rw [refreshLoan,site.stateAt]; exact timer
  apply frame
  intro reg hit
  simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · exact outside
  · exact noTable
  · exact noTimer

end Discv5.OnAddNode.Handshake.X86_64
