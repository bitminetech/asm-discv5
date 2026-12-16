import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.Handoff
import ImportedProofs.Discv5PacketEncode.RISCV64ListFrame

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open EthLibPacket.Networking.Discv5
variable {i : Input} {a : Authdata}

theorem prepare_mask (linked : LinkedImage) (p : Placement) (base : Address) (s : Machine)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .riscv64)
    (unique : UniqueBacking p l f text)
    (plainMap : HeaderMapping p f.plain.base)
    (maskMap : HeaderMapping p f.masked.base)
    (staged : Staged (ramView p s) l i a) :
    let t := plainListState linked p s base f.workingSP (BitVec.ofNat 64 (clear i a).size)
    let u := maskListState linked p t base f.workingSP
    BodyFrame l f text (ramView p s) (ramView p u) ∧
    PlainSlots (ramView p u) l f i a := by
  let t := plainListState linked p s base f.workingSP (BitVec.ofNat 64 (clear i a).size)
  have plainBase : f.workingSP + 112#64 = f.plain.base := by
    rw [f.list_addresses.1]
    simp [Frame.listBias,arch]
  have plainFit := descriptor_inside f.plain (w.stack.area_address 2).2.1
    (by change 24 ≤ 520; decide)
  rw [← plainBase] at plainMap
  have plainOwn : ∀ y, Crypto.Baseline.Region.Contains ⟨f.workingSP + 112#64,24⟩ y →
      (packetScope l f text).exclusive y := by
    rw [plainBase]
    exact fun y h => .inl ((w.stack.area_address 2).2.2 _ (plainFit.2 y h))
  have plainRun := plainList_frame (l := l) (f := f) (text := text) linked p s base f.workingSP (BitVec.ofNat 64 (clear i a).size) plainMap unique plainOwn
    (by rw [plainBase]; exact plainFit.1)
  have plainDesc := plainList_descriptor linked p s base f.workingSP (BitVec.ofNat 64 (clear i a).size) plainMap
  rw [plainBase] at plainRun plainDesc
  have count := Segment.counts sizes
  rw [← count.1,count.2.2] at plainDesc
  have maskBase : f.workingSP + 632#64 = f.masked.base := by
    rw [f.list_addresses.2.1]
    simp [Frame.listBias,arch]
  have maskFit := descriptor_inside f.masked (w.stack.area_address 3).2.1
    (by change 24 ≤ 520; decide)
  rw [← maskBase] at maskMap
  have maskOwn : ∀ y, Crypto.Baseline.Region.Contains ⟨f.workingSP + 632#64,24⟩ y →
      (packetScope l f text).exclusive y := by
    rw [maskBase]
    exact fun y h => .inl ((w.stack.area_address 3).2.2 _ (maskFit.2 y h))
  have maskRun := maskList_frame (l := l) (f := f) (text := text) linked p t base f.workingSP maskMap unique maskOwn
    (by rw [maskBase]; exact maskFit.1)
  have maskDesc := maskList_descriptor linked p t base f.workingSP maskMap
  rw [maskBase] at maskRun maskDesc
  have first := WriteFrame.retained (j := 2) plainRun plainFit
  have second := WriteFrame.retained (j := 3) maskRun maskFit
  exact ⟨(first.body_frame w (by decide)).join (second.body_frame w (by decide)),
    staged.slots w sizes plainRun plainDesc maskRun maskDesc⟩

theorem prepare_seal (linked : LinkedImage) (p : Placement) (base : Address) (s : Machine)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .riscv64)
    (unique : UniqueBacking p l f text)
    (cipherMap : HeaderMapping p f.ciphertext.base)
    (packet : PacketPrefix (ramView p s) l i a) :
    let t := cipherListState linked p s base f.workingSP
    BodyFrame l f text (ramView p s) (ramView p t) ∧
    SealReady (ramView p t) l f i a := by
  have cipherBase : f.workingSP + 1152#64 = f.ciphertext.base := by
    rw [f.list_addresses.2.2.1]
    simp [Frame.listBias,arch]
  have cipherFit := descriptor_inside f.ciphertext (w.stack.area_address 4).2.1
    (by change 24 ≤ 1304; decide)
  rw [← cipherBase] at cipherMap
  have cipherOwn : ∀ y, Crypto.Baseline.Region.Contains ⟨f.workingSP + 1152#64,24⟩ y →
      (packetScope l f text).exclusive y := by
    rw [cipherBase]
    exact fun y h => .inl ((w.stack.area_address 4).2.2 _ (cipherFit.2 y h))
  have cipherRun := cipherList_frame (l := l) (f := f) (text := text) linked p s base f.workingSP cipherMap unique cipherOwn
    (by rw [cipherBase]; exact cipherFit.1)
  have cipherDesc := cipherList_descriptor linked p s base f.workingSP cipherMap
  rw [cipherBase] at cipherRun cipherDesc
  have kept := WriteFrame.retained (j := 4) cipherRun cipherFit
  exact ⟨kept.body_frame w (by decide),packet.init_seal w sizes cipherRun cipherDesc⟩

end Discv5.PacketEncode.RISCV64
