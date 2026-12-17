import ImportedProofs.Discv5OnFindNode.RISCV64ChildArgs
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

structure ParseCarry (s t : Machine) : Prop where
  ix : t.regs.get? .x18 = s.regs.get? .x18
  limitReg : t.regs.get? .x19 = s.regs.get? .x19
  baseReg : t.regs.get? .x25 = s.regs.get? .x25
  nDist : t.regs.get? .x20 = s.regs.get? .x20

theorem item_entry (o : Start p base l i d code initial)
    (h : Pinned p base l code initial (sitePC base 38) s)
    (data : Supplied l i d (ramView p s))
    (child : OnFindNode.Child i.query j z)
    (addr : s.regs.get? .x11 = some (location l i.query j))
    (guard : Guard p base initial s)
    (host : ItemUInt.RISCV64.FindMapping (ReqidOut.RISCV64.layout p) (item_uintCall s base l.scratch.base) (childPC base .item_uint) code) :
    BodyReplay base (link initial) s (item_uintEvents base) (item_uintCall s base l.scratch.base) ∧
    ItemUInt.RISCV64.Entry (ReqidOut.RISCV64.layout p) (item_uintCall s base l.scratch.base) (childPC base .item_uint) := by
  exact ⟨(item_uint_call guard h.pc h.work (o.aligned _)).1,
    (item_args o h data child addr).enter o host (item_handoff h).pc⟩

theorem item_post {xs} (o : Start p base l i d code initial)
    (h : Pinned p base l code initial (sitePC base 38) s)
    (data : Supplied l i d (ramView p s))
    (child : OnFindNode.Child i.query j z)
    (addr : s.regs.get? .x11 = some (location l i.query j))
    (entry : ItemUInt.RISCV64.Entry (ReqidOut.RISCV64.layout p) (item_uintCall s base l.scratch.base) (childPC base .item_uint))
    (run : ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .item_uint) (item_uintCall s base l.scratch.base) t xs) :
    Pinned p base l code initial (sitePC base 40) t ∧ Setup l code (ramView p s) (ramView p t) ∧
    ParseCarry s t ∧
    t.regs.get? .x11 = some ((if (scalar z).isSome then 1#64 else 0#64)) ∧
    (∀ v, scalar z = some v → t.regs.get? .x10 = some (v)) := by
  have abi := item_abi links.item entry run
  obtain ⟨pins,setup⟩ := (item_handoff h).leaf abi
  have saved := abi.1.saved
  refine ⟨pins,setup,?_,(item_args o h data child addr).status links.item entry run⟩
  refine ⟨?_,?_,?_,?_⟩
  · have eq : t.regs.get? .x18 = (item_uintCall s base l.scratch.base).regs.get? .x18 := (saved 3 (by decide))
    rw [eq]
    unfold item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · have eq : t.regs.get? .x19 = (item_uintCall s base l.scratch.base).regs.get? .x19 := (saved 4 (by decide))
    rw [eq]
    unfold item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · have eq : t.regs.get? .x25 = (item_uintCall s base l.scratch.base).regs.get? .x25 := (saved 10 (by decide))
    rw [eq]
    unfold item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · have eq : t.regs.get? .x20 = (item_uintCall s base l.scratch.base).regs.get? .x20 := (saved 5 (by decide))
    rw [eq]
    unfold item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

structure ScanCarry (s t : Machine) : Prop where
  nDist : t.regs.get? .x20 = s.regs.get? .x20
  outCount : t.regs.get? .x21 = s.regs.get? .x21
  baseReg : t.regs.get? .x25 = s.regs.get? .x25
  peer : t.regs.get? .x23 = s.regs.get? .x23
  remaining : t.regs.get? .x24 = s.regs.get? .x24
  value : t.regs.get? .x22 = s.regs.get? .x22

theorem log_entry (o : Start p base l i d code initial)
    (h : Pinned p base l code initial (sitePC base 97) s)
    (data : Supplied l i d (ramView p s))
    (fit : j < 442) (activeSlot : active i j)
    (localId : s.regs.get? .x10 = some (l.state+72#64))
    (peer : s.regs.get? .x23 = some (memberAt l j))
    (guard : Guard p base initial s)
    (host : LogDistance.RISCV64.FindMapping (view p (log_distanceCall s base (memberAt l j))) (log_distanceCall s base (memberAt l j)) (childPC base .log_distance) code) :
    BodyReplay base (link initial) s (log_distanceEvents base) (log_distanceCall s base (memberAt l j)) ∧
    LogDistance.RISCV64.Entry (view p (log_distanceCall s base (memberAt l j))) (log_distanceCall s base (memberAt l j)) (childPC base .log_distance) := by
  exact ⟨(log_distance_call guard h.pc peer (o.aligned _)).1,
    (log_args o h data fit activeSlot localId peer).enter o host (peer_handoff j h).pc⟩

theorem log_post {xs} (o : Start p base l i d code initial)
    (h : Pinned p base l code initial (sitePC base 97) s)
    (data : Supplied l i d (ramView p s))
    (fit : j < 442) (activeSlot : active i j)
    (localId : s.regs.get? .x10 = some (l.state+72#64))
    (peer : s.regs.get? .x23 = some (memberAt l j))
    (entry : LogDistance.RISCV64.Entry (view p (log_distanceCall s base (memberAt l j))) (log_distanceCall s base (memberAt l j)) (childPC base .log_distance))
    (run : LogDistance.RISCV64.Completed (childPC base .log_distance) (log_distanceCall s base (memberAt l j)) t xs) :
    Pinned p base l code initial (sitePC base 99) t ∧ Setup l code (ramView p s) (ramView p t) ∧
    ScanCarry s t ∧
    t.regs.get? .x10 = some (BitVec.ofNat 64 (distance i j)) := by
  have abi := distance_abi links.distance entry run
  obtain ⟨pins,setup⟩ := (peer_handoff j h).leaf abi
  have saved := abi.1.saved
  refine ⟨pins,setup,?_,(log_args o h data fit activeSlot localId peer).returned links.distance entry run⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have eq : t.regs.get? .x20 = (log_distanceCall s base (memberAt l j)).regs.get? .x20 := (saved 5 (by decide))
    rw [eq]
    unfold log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · have eq : t.regs.get? .x21 = (log_distanceCall s base (memberAt l j)).regs.get? .x21 := (saved 6 (by decide))
    rw [eq]
    unfold log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · have eq : t.regs.get? .x25 = (log_distanceCall s base (memberAt l j)).regs.get? .x25 := (saved 10 (by decide))
    rw [eq]
    unfold log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · have eq : t.regs.get? .x23 = (log_distanceCall s base (memberAt l j)).regs.get? .x23 := (saved 8 (by decide))
    rw [eq]
    unfold log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · have eq : t.regs.get? .x24 = (log_distanceCall s base (memberAt l j)).regs.get? .x24 := (saved 9 (by decide))
    rw [eq]
    unfold log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · have eq : t.regs.get? .x22 = (log_distanceCall s base (memberAt l j)).regs.get? .x22 := (saved 7 (by decide))
    rw [eq]
    unfold log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

end Discv5.OnFindNode.RISCV64
