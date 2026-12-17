import ImportedProofs.Discv5OnFindNode.X86_64Handoff
import ImportedProofs.Discv5OnFindNode.X86_64Boot
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {auth : MsgFinish.X86_64.Authority}

open EthLib.Serialization.Rlp (Item)
variable {z : Item}

theorem item_args (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 29) s)
    (data : Supplied l i d (byteView s.mem))
    (child : OnFindNode.Child i.query j z)
    (addr : s.regs.rsi = location l i.query j) :
    ItemArgs l (location l i.query j) z (item_uintCall initial.rip s) := by
  have call := item_handoff o h
  have v := o.before.valid
  have e := (data.keep (unchanged_preserved call.setup.same)).decoded
  have fits := child_bounds child
  have bound := Nat.lt_of_lt_of_le fits.1 fits.2.2
  have valid := (descriptor_in j bound (e.records_in v).1).1
  have short : (Crypto.Baseline.Region.mk (location l i.query j) 24).Valid := by
    change (location l i.query j).toNat + 32 ≤ 2^64 at valid
    change (location l i.query j).toNat + 24 ≤ 2^64
    omega
  have small : (describe z).payload.length ≤ 1280 := by
    obtain ⟨left,right,ok,_⟩ := child
    exact data.well.bounded _ ok z (by simp)
  exact ⟨call.toAtChild,h.work,addr,(e.child j z child).2,e.nonzero v bound,small,short⟩

theorem log_args (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 72) s)
    (data : Supplied l i d (byteView s.mem))
    (fit : j < 442) (activeSlot : active i j)
    (localId : s.regs.rdi = l.state+72#64)
    (peer : s.regs.rbx = memberAt l j) :
    LogArgs l i j (log_distanceCall initial.rip s) := by
  have call := peer_handoff o h
  have nodes := (data.keep (unchanged_preserved call.setup.same)).routing
  exact ⟨call.toAtChild,localId,peer,fit,activeSlot,nodes⟩

end Discv5.OnFindNode.X86_64
