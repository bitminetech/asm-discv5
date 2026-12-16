import ImportedProofs.Discv5PacketEncode.RISCV64WordFrame

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

theorem aadList_frame (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (head header : Address)
    (mapping : HeaderMapping p (head + 528#64))
    (unique : UniqueBacking p l f text)
    (owned : ∀ y, Crypto.Baseline.Region.Contains ⟨(head + 528#64),24⟩ y → (packetScope l f text).exclusive y)
    (fit : Crypto.Baseline.Region.Valid ⟨(head + 528#64),24⟩) :
    WriteFrame l f text (ramView p s) (ramView p (aadListState linked p s base head header)) ⟨(head + 528#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) mapping unique owned s 536 (header).toNat fit
  dsimp only at words
  rw [BitVec.ofNat_toNat] at words
  simp only [BitVec.add_assoc] at words
  exact words

theorem plainList_frame (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (sp header : Address)
    (mapping : HeaderMapping p (sp + 112#64))
    (unique : UniqueBacking p l f text)
    (owned : ∀ y, Crypto.Baseline.Region.Contains ⟨(sp + 112#64),24⟩ y → (packetScope l f text).exclusive y)
    (fit : Crypto.Baseline.Region.Valid ⟨(sp + 112#64),24⟩) :
    WriteFrame l f text (ramView p s) (ramView p (plainListState linked p s base sp header)) ⟨(sp + 112#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) mapping unique owned s 520 (header - 16#64).toNat fit
  dsimp only at words
  rw [BitVec.ofNat_toNat] at words
  simp only [plainListState,plainList6,plainList5,plainList4,plainList3,plainList2,plainList1,BitVec.add_zero]
  exact words

theorem maskList_frame (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (sp : Address)
    (mapping : HeaderMapping p (sp + 632#64))
    (unique : UniqueBacking p l f text)
    (owned : ∀ y, Crypto.Baseline.Region.Contains ⟨(sp + 632#64),24⟩ y → (packetScope l f text).exclusive y)
    (fit : Crypto.Baseline.Region.Valid ⟨(sp + 632#64),24⟩) :
    WriteFrame l f text (ramView p s) (ramView p (maskListState linked p s base sp)) ⟨(sp + 632#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) mapping unique owned s 520 0 fit
  dsimp only at words
  simp only [maskListState,maskList5,maskList4,maskList3,maskList2,maskList1,BitVec.add_zero]
  exact words

theorem wireList_frame (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (out total : Address)
    (mapping : HeaderMapping p (out))
    (unique : UniqueBacking p l f text)
    (owned : ∀ y, Crypto.Baseline.Region.Contains ⟨(out),24⟩ y → (packetScope l f text).exclusive y)
    (fit : Crypto.Baseline.Region.Valid ⟨(out),24⟩) :
    WriteFrame l f text (ramView p s) (ramView p (wireListState linked p s base out total)) ⟨(out),24⟩ := by
  have words := publish_frame (l := l) (f := f) (text := text) mapping unique owned s (total).toNat fit
  dsimp only at words
  rw [BitVec.ofNat_toNat] at words
  exact words

theorem cipherList_frame (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (sp : Address)
    (mapping : HeaderMapping p (sp + 1152#64))
    (unique : UniqueBacking p l f text)
    (owned : ∀ y, Crypto.Baseline.Region.Contains ⟨(sp + 1152#64),24⟩ y → (packetScope l f text).exclusive y)
    (fit : Crypto.Baseline.Region.Valid ⟨(sp + 1152#64),24⟩) :
    WriteFrame l f text (ramView p s) (ramView p (cipherListState linked p s base sp)) ⟨(sp + 1152#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) mapping unique owned s 1304 0 fit
  dsimp only at words
  simp only [cipherListState,cipherList5,cipherList4,cipherList3,cipherList2,cipherList1,BitVec.add_zero]
  exact words

end Discv5.PacketEncode.RISCV64
