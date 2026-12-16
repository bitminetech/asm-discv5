import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.Handoff
import ImportedProofs.Discv5PacketEncode.X86_64ListFrame

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline (Address)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open EthLibPacket.Networking.Discv5
variable {i : Input} {a : Authdata}

theorem prepare_mask (base : Address) (s : Cpu)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64)
    (sp : s.regs.rsp = f.workingSP)
    (header : s.regs.rax = BitVec.ofNat 64 (clear i a).size)
    (staged : Staged (byteView s.mem) l i a) :
    let t := plainListState base s
    let u := maskListState base t
    BodyFrame l f text (byteView s.mem) (byteView u.mem) ∧
    PlainSlots (byteView u.mem) l f i a := by
  let t := plainListState base s
  have next : t.regs.rsp = s.regs.rsp := rfl
  have plainBase : s.regs.rsp = f.plain.base := by
    rw [sp,f.list_addresses.1]
    simp [Frame.listBias,arch]
  have plainFit := descriptor_inside f.plain (w.stack.area_address 2).2.1
    (by change 24 ≤ 520; decide)
  have plainRun := plainList_frame (l := l) (f := f) (text := text) base s
    (by rw [plainBase]; exact plainFit.1)
  have plainDesc := plainList_descriptor base s
  rw [plainBase] at plainRun plainDesc
  have count := Segment.counts sizes
  rw [header,← count.1,count.2.2] at plainDesc
  have maskBase : t.regs.rsp + 520#64 = f.masked.base := by
    rw [next,sp,f.list_addresses.2.1]
    simp [Frame.listBias,arch]
  have maskFit := descriptor_inside f.masked (w.stack.area_address 3).2.1
    (by change 24 ≤ 520; decide)
  have maskRun := maskList_frame (l := l) (f := f) (text := text) base t
    (by rw [maskBase]; exact maskFit.1)
  have maskDesc := maskList_descriptor base t
  rw [maskBase] at maskRun maskDesc
  have first := WriteFrame.retained (j := 2) plainRun plainFit
  have second := WriteFrame.retained (j := 3) maskRun maskFit
  exact ⟨(first.body_frame w (by decide)).join (second.body_frame w (by decide)),
    staged.slots w sizes plainRun plainDesc maskRun maskDesc⟩

theorem prepare_seal (base : Address) (s : Cpu)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64)
    (sp : s.regs.rsp = f.workingSP)
    (packet : PacketPrefix (byteView s.mem) l i a) :
    let t := cipherListState base s
    BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
    SealReady (byteView t.mem) l f i a := by
  have cipherBase : s.regs.rsp + 1040#64 = f.ciphertext.base := by
    rw [sp,f.list_addresses.2.2.1]
    simp [Frame.listBias,arch]
  have cipherFit := descriptor_inside f.ciphertext (w.stack.area_address 4).2.1
    (by change 24 ≤ 1304; decide)
  have cipherRun := cipherList_frame (l := l) (f := f) (text := text) base s
    (by rw [cipherBase]; exact cipherFit.1)
  have cipherDesc := cipherList_descriptor base s
  rw [cipherBase] at cipherRun cipherDesc
  have kept := WriteFrame.retained (j := 4) cipherRun cipherFit
  exact ⟨kept.body_frame w (by decide),packet.init_seal w sizes cipherRun cipherDesc⟩

end Discv5.PacketEncode.X86_64
