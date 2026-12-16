import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.Handoff
import ImportedProofs.Discv5PacketEncode.ARM64ListFrame

namespace Discv5.PacketEncode.ARM64

open Crypto.Baseline (Address)
open Arm64

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open EthLibPacket.Networking.Discv5
variable {i : Input} {a : Authdata}

theorem prepare_mask (s : State)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .arm64)
    (sp : s.sp = f.workingSP)
    (header : s.readReg64 (.gpr 25) = BitVec.ofNat 64 (clear i a).size)
    (staged : Staged s.mem l i a) :
    let t := plainListState s
    let u := maskListState t
    BodyFrame l f text s.mem u.mem ∧
    PlainSlots u.mem l f i a := by
  let t := plainListState s
  have next : t.sp = s.sp := rfl
  have plainBase : s.sp = f.plain.base := by
    rw [sp,f.list_addresses.1]
    simp [Frame.listBias,arch]
  have plainFit := descriptor_inside f.plain (w.stack.area_address 2).2.1
    (by change 24 ≤ 520; decide)
  have plainRun := plainList_frame (l := l) (f := f) (text := text) s
    (by rw [plainBase]; exact plainFit.1)
  have plainDesc := plainList_descriptor s
  rw [plainBase] at plainRun plainDesc
  have count := Segment.counts sizes
  rw [header,← count.1,count.2.2] at plainDesc
  have maskBase : t.sp + 520#64 = f.masked.base := by
    rw [next,sp,f.list_addresses.2.1]
    simp [Frame.listBias,arch]
  have maskFit := descriptor_inside f.masked (w.stack.area_address 3).2.1
    (by change 24 ≤ 520; decide)
  have maskRun := maskList_frame (l := l) (f := f) (text := text) t
    (by rw [maskBase]; exact maskFit.1)
  have maskDesc := maskList_descriptor t
  rw [maskBase] at maskRun maskDesc
  have first := WriteFrame.retained (j := 2) plainRun plainFit
  have second := WriteFrame.retained (j := 3) maskRun maskFit
  exact ⟨(first.body_frame w (by decide)).join (second.body_frame w (by decide)),
    staged.slots w sizes plainRun plainDesc maskRun maskDesc⟩

theorem prepare_seal (s : State)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .arm64)
    (sp : s.sp = f.workingSP)
    (packet : PacketPrefix s.mem l i a) :
    let t := cipherListState s
    BodyFrame l f text s.mem t.mem ∧
    SealReady t.mem l f i a := by
  have cipherBase : s.sp + 1040#64 = f.ciphertext.base := by
    rw [sp,f.list_addresses.2.2.1]
    simp [Frame.listBias,arch]
  have cipherFit := descriptor_inside f.ciphertext (w.stack.area_address 4).2.1
    (by change 24 ≤ 1304; decide)
  have cipherRun := cipherList_frame (l := l) (f := f) (text := text) s
    (by rw [cipherBase]; exact cipherFit.1)
  have cipherDesc := cipherList_descriptor s
  rw [cipherBase] at cipherRun cipherDesc
  have kept := WriteFrame.retained (j := 4) cipherRun cipherFit
  exact ⟨kept.body_frame w (by decide),packet.init_seal w sizes cipherRun cipherDesc⟩

end Discv5.PacketEncode.ARM64
