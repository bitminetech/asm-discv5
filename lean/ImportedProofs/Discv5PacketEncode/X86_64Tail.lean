import ImportedProofs.Discv5PacketEncode.X86_64RegKeep
import ImportedProofs.Discv5PacketEncode.X86_64ListFrame
import ImportedProofs.Discv5PacketEncode.ParentFrame

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 40000
set_option maxHeartbeats 900000

variable {l : Layout} {i : Input} {s : Cpu} {targets : Children} {calls : CallWords}

open EthLibPacket.Networking.Discv5
variable {a : Authdata} {t u : Cpu}

variable {f : Discv5.PacketEncode.Frame} {text : Discv5.Baseline.Address → Prop}

open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Bucket.X86_64 (read_write_word)

def Lengths (s : Cpu) (i : Input) (a : Authdata) : Prop :=
  s.mem.readSize .q (s.regs.rsp + 2344#64) = BitVec.ofNat 64 (clear i a).size ∧
  s.mem.readSize .q (s.regs.rsp + 2352#64) = BitVec.ofNat 64 (resultBytes i a).size

def TailPointer (s : Cpu) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Prop :=
  s.mem.readSize .q (s.regs.rsp + 2360#64) = Segment.sealedBody.dst l f i a

theorem metadata_address (arch : f.isa = .x86_64) :
    f.metadata.base = f.workingSP + 2344#64 ∧ f.metadata.bytes = 24 := by
  rw [f.list_addresses.2.2.2]
  simp [Frame.metadata,Frame.listBias,Frame.slot,arch]

theorem Lengths.transport (data : Lengths s i a)
    (keep : BodyFrame l f text (byteView s.mem) (byteView t.mem))
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (after : t.regs.rsp = f.workingSP) : Lengths t i a := by
  obtain ⟨pos,size⟩ := metadata_address arch
  have x := keep.metadata.first (by omega)
  have y := keep.metadata.word 8 (by omega)
  rw [pos] at x
  rw [pos,BitVec.add_assoc] at y
  unfold Lengths at data ⊢
  rw [sp,byteView_read64,byteView_read64] at data
  rw [after,byteView_read64,byteView_read64]
  exact ⟨x.trans data.1,y.trans data.2⟩

theorem TailPointer.transport (data : TailPointer s l f i a)
    (keep : BodyFrame l f text (byteView s.mem) (byteView t.mem))
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (after : t.regs.rsp = f.workingSP) : TailPointer t l f i a := by
  obtain ⟨pos,size⟩ := metadata_address arch
  have tail := keep.metadata.word 16 (by omega)
  rw [pos,BitVec.add_assoc] at tail
  unfold TailPointer at data ⊢
  rw [sp,byteView_read64] at data
  rw [after,byteView_read64]
  exact tail.trans data

theorem save_tail {base : Val} (rel : Relocations base targets calls) (start : Cursor base calls 127 s)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (fit : Discv5.Baseline.Region.Valid ⟨base,extent⟩)
    (mapped : ∀ p, Discv5.Baseline.Region.Contains ⟨base,extent⟩ p → text p)
    (dest : s.regs.rax = Segment.masked.dst l f i a + Segment.masked.count i a)
    (packet : PacketPrefix (byteView s.mem) l i a) :
    let t := tailSlotState base s
    Path base s (tailSlotTrace s) t ∧ Cursor base calls 128 t ∧
    Preserved s t ∧ t.regs.rsp = f.workingSP ∧ TailPointer t l f i a ∧
    ReturnFrame l f text (byteView s.mem) (byteView t.mem) ∧ PacketPrefix (byteView t.mem) l i a := by
  obtain ⟨pos,size⟩ := metadata_address arch
  have addr : s.regs.rsp + 2360#64 = f.metadata.base + 16#64 := by
    rw [pos,sp,BitVec.add_assoc]; rfl
  have sub := Segment.slice (owner := f.metadata) (off := 16) (count := 8)
    (w.stack.area_address 5).2.1 (by omega)
  rw [← addr] at sub
  have sep (k : Nat) (hk : k < 8) :
      ¬Discv5.Baseline.Region.Contains ⟨base,extent⟩ (s.regs.rsp + 2360#64 + BitVec.ofNat 64 k) := by
    intro h
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ sub.1 k hk
    exact w.separate _ (.inl ((w.stack.area_address 5).2.2 _ (sub.2 _ hit))) (.inl (mapped _ h))
  obtain ⟨path,cursor,ptr,mem⟩ := tailSlot_path rel start fit sep
  let t := tailSlotState base s
  have changeWord : t.mem = s.mem.writeSize .q (s.regs.rsp + 2360#64) s.regs.rax := mem
  have keep : Retained l f text 5 (byteView s.mem).read8 (byteView t.mem).read8 := by
    have valid : Crypto.Baseline.Region.Valid ⟨f.metadata.base,24⟩ :=
      (descriptor_inside f.metadata (w.stack.area_address 5).2.1 size.ge).1
    have word := word_frame (l := l) (f := f) (text := text) s.mem f.metadata.base
      s.regs.rax 2 (by decide) valid
    have keep := WriteFrame.descriptor_retained (j := 5) word w.stack size.ge
    rw [changeWord,addr]
    exact keep
  refine ⟨path,cursor,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,ptr.trans sp,?_,
    keep.return_frame w (by decide),packet.retained w sizes keep⟩
  unfold TailPointer
  rw [ptr,mem,read_write_word,dest]
  exact (Segment.next l f sizes).1

end Discv5.PacketEncode.X86_64
