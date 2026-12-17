import ImportedProofs.Discv5OnNodes.RISCV64Access

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {parsed : Parsed (visitLayout l i j x)}

structure RecordArgs (l : Layout) (i : Input) (j : Nat) (s : Machine) : Prop where
  work : s.regs.get? .x10 = some l.scratch.base
  item : s.regs.get? .x11 = some (OnPong.location l i.query j)
  request : s.regs.get? .x12 = some (record l (indexOf i)).base
  lookup : s.regs.get? .x13 = some (lookupAddr l i)

theorem record_header (arch : l.isa = .riscv64) (v : (visitLayout l i j x).Valid)
    (ready : AtChild l s) (pc : s.regs.get? .PC = some base) (args : RecordArgs l i j s)
    (fields : Fields parsed (ramView p s)) (host : NodesRecord.RISCV64.VisitAccess (visitLayout l i j x) p s base) :
    NodesRecord.RISCV64.HeaderEntry (visitLayout l i j x) p s base := by
  have isa : (visitLayout l i j x).target = .riscv64 := by simp [visitLayout,machine,arch]
  have pos : stackPointer s = (visitLayout l i j x).sp := by
    simp [stackPointer,ready.sp,visitLayout,entrySP,Layout.linkBytes,PacketEncode.Frame.linkSize,arch,num]
  have low : 112 ≤ (stackPointer s).toNat := by
    rw [pos]
    have high := v.stackRoom
    rw [isa] at high
    exact Nat.le_trans (by decide : 112 ≤ NodesRecord.depth .riscv64) high
  have align : (stackPointer s).toNat % 16 = 0 := by
    rw [pos,v.stackAligned,isa]
    rfl
  have save : NodesRecord.RISCV64.SaveEntry p s base :=
    ⟨pc,by rw [stackPointer,ready.sp]; rfl,low,align,ready.live,
      host.text.callerValid,host.text.alignment,host.text.outside,host.text.callerLoaded,host.text.profile,host.text.fetchRam,host.text.stackWriteRam,host.text.normal,host.text.contiguous,host.text.disjoint⟩
  refine ⟨save,isa,pos,args.work,?_,args.request,args.lookup,?_,
    host.distinct,host.itemApart,host.linkReg,host.linkAligned,host.user,host.profile,host.fetchRam,host.readAddress,host.dataProfile,host.readRam⟩
  · rw [item_addr]; exact args.item
  · rw [← view_word]; exact fields.kind

end Discv5.OnNodes.RISCV64
