import ImportedProofs.Discv5OnFindNode.RISCV64Follow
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
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

theorem stored_other (p : Placement) (base : Address) (k : SiteIndex) (s : Machine)
    (addr w : Word) (r : Register) (pc : r ≠ .PC) (npc : r ≠ .nextPC) :
    (storedWord p base k s addr w).regs.get? r = s.regs.get? r := by
  unfold storedWord
  rw [read_put_other _ _ _ _ pc]
  change (put s .nextPC (fallPC base k)).regs.get? r = _
  rw [read_put_other _ _ _ _ npc]

theorem distance_aligned (o : Start p base l i d code initial) (room : j < 16) : (distances l j).toNat % 8 = 0 := by
  rw [distance_eq]
  have off := SendMessage.offset_nat o.before.valid.scratch.1 (off := 13280+j*8) (n := 8)
    (by have := o.before.valid.room; omega) (by decide)
  have := o.scratchAligned
  change (l.scratch.base + BitVec.ofNat 64 (13280+j*8)).toNat = _ at off
  rw [off]
  omega

theorem choice_aligned (o : Start p base l i d code initial) (room : j < 16) : (selectorAt l j).toNat % 8 = 0 := by
  rw [NodesSend.selector_eq]
  have off := SendMessage.offset_nat o.before.valid.scratch.1 (off := 13408+j*8) (n := 8)
    (by have := o.before.valid.room; omega) (by decide)
  have := o.scratchAligned
  change (l.scratch.base + BitVec.ofNat 64 (13408+j*8)).toNat = _ at off
  rw [off]
  omega

end Discv5.OnFindNode.RISCV64
