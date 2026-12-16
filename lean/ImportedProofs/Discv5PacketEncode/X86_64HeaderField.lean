import ImportedProofs.Discv5PacketEncode.X86_64HeaderBlock
import ImportedProofs.Discv5PacketEncode.HeaderCopy

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

variable {j next : HeaderPoint} {xs ys : List UInt8}

def HeaderMove (base : Address) (p : Children) (calls : CallWords) (g : Grants)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (j : HeaderPoint) (s : Cpu) (next : HeaderPoint) (ys : List UInt8) : Prop :=
  ∃ event t, HeaderBlock base p calls g l f i a text j s event t ∧
    HeaderAt base calls l f i a next ys t

theorem header_field {k : Field} (edge : HeaderCopy k j next)
    (proof : Equal Copy.X86_64.requirements)
    (rel : Relocations base p calls)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64)
    (start : HeaderAt base calls l f i a j xs s)
    (use : k.active l i) (pos : 552 + xs.length = k.outputOffset)
    (rights : CopyRights base p g (s) (nativeRegion l.inputArea) (nativeRegion (k.owner l)) (sitePC base (fieldTransfer k).resume)) :
    HeaderMove base p calls g l f i a text j s next (xs ++ k.bytes i) := by
  have entry : headerSite j = fieldSite k := by cases edge <;> rfl
  have exit : headerSite next = (fieldTransfer k).resume := by cases edge <;> rfl
  have before : previous l s k := by cases edge <;> exact start.ptr
  have pc := start.pc
  rw [entry] at pc
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,kept,frame,bytes⟩ :=
    clear_field k proof rel pc start.regs.head start.regs.out w sizes arch start.sp
      before use edge.header pos start.bytes rights
  rw [← exit] at resume
  have ptr : headerPointer l t next := by
    unfold Field.dst at endPtr
    rw [if_neg edge.header,BitVec.add_assoc] at endPtr
    cases edge <;> exact endPtr
  exact ⟨_,t,start.advance arch (.copy path effect) resume stack kept
    ((field_entry_ambient (p := p) (base := base) s k).trans
      (copy_ambient effect)) frame ptr bytes (.field edge tr)⟩

end Discv5.PacketEncode.X86_64
