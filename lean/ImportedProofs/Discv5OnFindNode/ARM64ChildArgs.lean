import ImportedProofs.Discv5OnFindNode.ARM64Handoff
import ImportedProofs.Discv5OnFindNode.ARM64Boot
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
variable {z : Item}

theorem item_args (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.pc 30) s)
    (data : Supplied l i d s.mem)
    (child : OnFindNode.Child i.query j z)
    (addr : s.readReg64 (.gpr 1) = location l i.query j) :
    ItemArgs l (location l i.query j) z (item_uintCall initial.pc s) := by
  have call := item_handoff h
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

theorem log_args (_o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.pc 79) s)
    (data : Supplied l i d s.mem)
    (fit : j < 442) (activeSlot : active i j)
    (localId : s.readReg64 (.gpr 0) = l.state+72#64)
    (peer : s.readReg64 (.gpr 25) = memberAt l j) :
    LogArgs l i j (log_distanceCall initial.pc s) := by
  have call := peer_handoff h
  have nodes := (data.keep (unchanged_preserved call.setup.same)).routing
  exact ⟨call.toAtChild,localId,peer,fit,activeSlot,nodes⟩

end Discv5.OnFindNode.ARM64
