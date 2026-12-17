import ImportedProofs.Discv5OnNodes.ARM64Access

namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {parsed : Parsed (visitLayout l i j x)}

structure RecordArgs (l : Layout) (i : Input) (j : Nat) (s : State) : Prop where
  work : s.readReg64 .x0 = l.scratch.base
  item : s.readReg64 .x1 = (OnPong.location l i.query j)
  request : s.readReg64 .x2 = (record l (indexOf i)).base
  lookup : s.readReg64 .x3 = (lookupAddr l i)

theorem record_header (arch : l.isa = .arm64) (v : (visitLayout l i j x).Valid)
    (ready : AtChild l s) (args : RecordArgs l i j s)
    (fields : Fields parsed s.mem) (host : NodesRecord.ARM64.VisitAccess (visitLayout l i j x) s) :
    NodesRecord.ARM64.HeaderEntry (visitLayout l i j x) s := by
  have isa : (visitLayout l i j x).target = .arm64 := by simp [visitLayout,machine,arch]
  have pos : s.sp = (visitLayout l i j x).sp := by
    simp [ready.sp,visitLayout,entrySP,Layout.linkBytes,PacketEncode.Frame.linkSize,arch,num]
  have low : 96 ≤ (s.sp).toNat := by
    rw [pos]
    have high := v.stackRoom
    rw [isa] at high
    exact Nat.le_trans (by decide : 96 ≤ NodesRecord.depth .arm64) high
  have align : (s.sp).toNat % 16 = 0 := by
    rw [pos,v.stackAligned,isa]
    rfl
  have save : NodesRecord.ARM64.SaveEntry s :=
    ⟨ready.live,host.text.callerImage,host.text.callerCodeValid,low,align,
      host.text.stackWrite,host.text.stackSeparate,host.text.continuationSeparate⟩
  refine ⟨save,isa,pos,args.work,?_,args.request,args.lookup,?_,
    host.grant,host.read⟩
  · rw [item_addr]; exact args.item
  · exact fields.kind

end Discv5.OnNodes.ARM64
