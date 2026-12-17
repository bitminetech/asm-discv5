import ImportedProofs.Discv5OnNodes.X86_64Access

namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {parsed : Parsed (visitLayout l i j x)}

structure RecordArgs (l : Layout) (i : Input) (j : Nat) (s : Cpu) : Prop where
  work : s.regs.rdi = l.scratch.base
  item : s.regs.rsi = (OnPong.location l i.query j)
  request : s.regs.rdx = (record l (indexOf i)).base
  lookup : s.regs.rcx = (lookupAddr l i)

theorem record_header (g : Bounds l code) (arch : l.isa = .x86_64) (v : (visitLayout l i j x).Valid)
    (ready : AtChild l s) (args : RecordArgs l i j s)
    (fields : Fields parsed (byteView s.mem)) (host : NodesRecord.X86_64.VisitAccess (visitLayout l i j x) s) :
    NodesRecord.X86_64.HeaderEntry (visitLayout l i j x) s := by
  have isa : (visitLayout l i j x).target = .x86_64 := by simp [visitLayout,machine,arch]
  have pos : s.regs.rsp = (visitLayout l i j x).sp := by
    simp [ready.sp,visitLayout,entrySP,Layout.linkBytes,PacketEncode.Frame.linkSize,arch,num]
  have low : 72 ≤ (s.regs.rsp).toNat := by
    rw [pos]
    have high := v.stackRoom
    rw [isa] at high
    exact Nat.le_trans (by decide : 72 ≤ NodesRecord.depth .x86_64) high
  have save : NodesRecord.X86_64.SaveEntry s :=
    ⟨ready.live,host.text.ownImage,host.text.codeValid,low,
      host.text.stackSeparate,host.text.returnOutside⟩
  refine ⟨save,isa,pos,args.work,?_,args.request,args.lookup,?_,
    host.canonicalExit,host.canonicalReturn,?_⟩
  · rw [item_addr]; exact args.item
  · rw [byteView_read64]; exact fields.kind
  · have bound := (top l).isLt
    have range : 8 ≤ (top l).toNat := by
      have b := stack_top g
      have sz : l.linkBytes = 8 := by simp [Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
      omega
    rw [ready.sp,BitVec.toNat_sub_of_le (by exact range)]
    change (top l).toNat - 8 + 8 ≤ 2^64
    omega

end Discv5.OnNodes.X86_64
