import ImportedProofs.Discv5PacketEncode.RISCV64Views

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

theorem aadList_descriptor (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (head header : Address)
    (mapping : HeaderMapping p (head + 528#64)) :
    Descriptor (ramView p (aadListState linked p s base head header))
      (head + 528#64) 536 (header).toNat := by
  have words := init_words mapping s 536 (header).toNat
  dsimp only at words
  rw [BitVec.ofNat_toNat] at words
  simp only [BitVec.add_assoc] at words
  exact words

theorem plainList_descriptor (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (sp header : Address)
    (mapping : HeaderMapping p (sp + 112#64)) :
    Descriptor (ramView p (plainListState linked p s base sp header))
      (sp + 112#64) 520 (header - 16#64).toNat := by
  have words := init_words mapping s 520 (header - 16#64).toNat
  dsimp only at words
  rw [BitVec.ofNat_toNat] at words
  simp only [plainListState,plainList6,plainList5,plainList4,plainList3,plainList2,plainList1,BitVec.add_zero]
  exact words

theorem maskList_descriptor (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (sp : Address)
    (mapping : HeaderMapping p (sp + 632#64)) :
    Descriptor (ramView p (maskListState linked p s base sp))
      (sp + 632#64) 520 0 := by
  have words := init_words mapping s 520 0
  dsimp only at words
  simp only [maskListState,maskList5,maskList4,maskList3,maskList2,maskList1,BitVec.add_zero]
  exact words

theorem wireList_descriptor (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (out total : Address)
    (mapping : HeaderMapping p (out)) (cap : Nat)
    (size : (ramView p s).read64 (out) = BitVec.ofNat 64 cap) :
    Descriptor (ramView p (wireListState linked p s base out total))
      (out) cap (total).toNat := by
  have words := publish_words mapping s cap (total).toNat size
  dsimp only at words
  rw [BitVec.ofNat_toNat] at words
  exact words

theorem cipherList_descriptor (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) (sp : Address)
    (mapping : HeaderMapping p (sp + 1152#64)) :
    Descriptor (ramView p (cipherListState linked p s base sp))
      (sp + 1152#64) 1304 0 := by
  have words := init_words mapping s 1304 0
  dsimp only at words
  simp only [cipherListState,cipherList5,cipherList4,cipherList3,cipherList2,cipherList1,BitVec.add_zero]
  exact words

end Discv5.PacketEncode.RISCV64
