import ImportedProofs.Discv5OnFindNode.RISCV64Handoff
import ImportedProofs.Discv5OnFindNode.RISCV64Boot
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
variable {z : Item}

theorem item_args (o : Start p base l i d code initial)
    (h : Pinned p base l code initial (sitePC base 38) s)
    (data : Supplied l i d (ramView p s))
    (child : OnFindNode.Child i.query j z)
    (addr : s.regs.get? .x11 = some (location l i.query j)) :
    ItemArgs p l (location l i.query j) z (item_uintCall s base l.scratch.base) := by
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
  let u := (item_uintCall s base l.scratch.base)
  have work : u.regs.get? .x10 = some l.scratch.base := by
    unfold u item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  have own : u.regs.get? .x11 = some (location l i.query j) := by
    unfold u item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact addr
  have back : u.regs.get? .x1 = some (sitePC base 40) := by
    unfold u item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  change ItemArgs p l (location l i.query j) z u
  refine ⟨call.toAtChild,?_,?_,(e.child j z child).2,e.nonzero v bound,small,short,?_,?_,?_,?_⟩
  · rw [ItemUInt.RISCV64.scratch,work]; rfl
  · rw [ItemUInt.RISCV64.item,own]; rfl
  · rw [e.location_nat v bound,e.origin_nat v]
    have := o.scratchAligned
    have := e.aligned
    omega
  · rw [ItemUInt.RISCV64.scratch,work]; rfl
  · rw [ItemUInt.RISCV64.item,own]; rfl
  · rw [ItemUInt.RISCV64.link,back]; rfl

theorem log_args (_o : Start p base l i d code initial)
    (h : Pinned p base l code initial (sitePC base 97) s)
    (data : Supplied l i d (ramView p s))
    (fit : j < 442) (activeSlot : active i j)
    (localId : s.regs.get? .x10 = some (l.state+72#64))
    (_peer : s.regs.get? .x23 = some (memberAt l j)) :
    LogArgs p l i j (log_distanceCall s base (memberAt l j)) := by
  have call := peer_handoff j h
  have nodes := (data.keep (unchanged_preserved call.setup.same)).routing
  let u := (log_distanceCall s base (memberAt l j))
  have left : u.regs.get? .x10 = some (l.state+72#64) := by
    unfold u log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact localId
  have right : u.regs.get? .x11 = some (memberAt l j) := by
    unfold u log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  have back : u.regs.get? .x1 = some (sitePC base 99) := by
    unfold u log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  change LogArgs p l i j u
  refine ⟨call.toAtChild,?_,?_,fit,activeSlot,nodes,?_,?_,?_⟩
  · rw [LogDistance.RISCV64.pointer,left]; rfl
  · rw [LogDistance.RISCV64.rightPointer,right]; rfl
  · rw [LogDistance.RISCV64.pointer,left]; rfl
  · rw [LogDistance.RISCV64.rightPointer,right]; rfl
  · rw [link,back]; rfl

end Discv5.OnFindNode.RISCV64
