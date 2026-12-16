import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.Handoff
import ImportedProofs.Discv5PacketEncode.X86_64Slots

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline (Address)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open EthLibPacket.Networking.Discv5
variable {i : Input} {a : Authdata}

theorem publish_mask (base : Address) (s : Cpu)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64)
    (sp : s.regs.rsp = f.workingSP)
    (out : s.regs.r14 = l.packet.base)
    (total : s.mem.readSize .q (s.regs.rsp + 2352#64) = BitVec.ofNat 64 (resultBytes i a).size)
    (masked : Masked (byteView s.mem) l f i a) :
    let t := wireListState base s
    BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
    WireStart (byteView t.mem) l f i a := by
  have fit := descriptor_inside l.packet w.valid.packet.1 (by have := sizes.packet_room; omega)
  have bound := sizes.wireBound
  have run := wireList_frame (l := l) (f := f) (text := text) base s
    (by rw [out]; exact fit.1)
  have words := wireList_descriptor base s l.packet.bytes
    (by rw [out]; exact masked.capacity)
  have first := word_frame (l := l) (f := f) (text := text)
    s.mem l.packet.base 24#64 1 (by decide) fit.1
  have same : SameBytes (byteView s.mem)
      (byteView (s.mem.writeSize .q (l.packet.base + 8#64) 24#64)) f.metadata :=
    first.stack_slot w.stack (j := 5) (by decide)
      (fun y h => w.packet y ⟨(w.stack.area_address 5).2.2 _ h.1,fit.2 _ h.2⟩)
  have addr : s.regs.rsp + 2352#64 = f.metadata.base + 8#64 := by
    rw [sp,f.list_addresses.2.2.2,BitVec.add_assoc]
    simp [Frame.listBias,arch]
  have saved := same.word 8 (by simp [Frame.metadata,Frame.slot,arch])
  rw [byteView_read64,addr] at total
  rw [out] at run
  rw [out,byteView_read64,addr,saved,total] at words
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at words
  exact ⟨run.outside_stack w (fun p h => .inr (fit.2 p h)),masked.publish w sizes run words⟩

end Discv5.PacketEncode.X86_64
