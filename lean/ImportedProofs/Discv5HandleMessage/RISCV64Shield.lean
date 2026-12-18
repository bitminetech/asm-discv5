import ImportedProofs.Discv5HandleMessage.Shield
import ImportedProofs.Discv5HandleMessage.RISCV64Select

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

variable {d : SendMessage.Input} {code : Address → Prop}

open Discv5.Bucket.RISCV64 (patchWord patch_word_outside)
open OnPong.RISCV64 (Contiguous)

theorem protect_word (free : ∀ z, code z → ¬l.scratch.Contains z) (unique : Reply.RISCV64.Unique p l code) (t : Machine) (q w : Address)
    (slot : WordSlot l q) (linear : Contiguous p q) :
    Shield code (ramView p t) (ramView p (patchWord t (p.physical q) w)) := by
  constructor
  intro z hit
  have outside : ∀ j < 8, p.physical z ≠ p.physical q + BitVec.ofNat 64 j := by
    intro j hj eq
    have inside := slot.inside.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ slot.inside.1 j hj)
    have same := unique z _ (.inl hit) (.inr (.inr (.inr (.inr (.inl inside)))))
      (eq.trans (linear j hj).symm)
    exact free z hit (same.symm ▸ inside)
  exact congrArg (fun b : Option (BitVec 8) => b.getD 0)
    (patch_word_outside (s := t) (value := w) outside)

theorem fill_shield (v : l.Valid d) (free : ∀ z, code z → ¬l.scratch.Contains z) (unique : Reply.RISCV64.Unique p l code) (len src count : Address)
    (a : Contiguous p ((encodedArea l).base+16#64)) (b : Contiguous p (encodedArea l).base)
    (c : Contiguous p ((encodedArea l).base+8#64)) :
    Shield code (ramView p s) (ramView p (fillState p base (encodedArea l).base len src count s)) := by
  let q := (encodedArea l).base
  let t := patchWord s (p.physical (q+16#64)) len
  let u := patchWord t (p.physical q) 1304
  have length := protect_word free unique s _ len (encoded_slot v (k := 16) (by decide)) a
  have capacity := protect_word free unique t _ 1304 (encoded_base v) b
  have offset := protect_word free unique u _ 24 (encoded_slot v (k := 8) (by decide)) c
  unfold fillState bodyCapacityState
  rw [BitVec.add_zero]
  exact (length.trans capacity).trans offset

theorem blank_shield (v : l.Valid d) (free : ∀ z, code z → ¬l.scratch.Contains z) (unique : Reply.RISCV64.Unique p l code) (len : Address)
    (a : Contiguous p (l.scratch.base+72#64)) (b : Contiguous p (l.scratch.base+64#64)) :
    Shield code (ramView p s) (ramView p (blankState p base l.scratch.base len s)) := by
  let t := patchWord s (p.physical (l.scratch.base+72#64)) len
  have count := protect_word free unique s _ len (id_count v) a
  have blank := protect_word free unique t _ 0 (id_base v) b
  exact count.trans blank

theorem enter_shield (v : l.Valid d) (free : ∀ z, code z → ¬l.scratch.Contains z) (unique : Reply.RISCV64.Unique p l code) (linear : Contiguous p (OnPong.itemsArea l).base) :
    Shield code (ramView p s) (ramView p (enterState p base l s)) := by
  unfold enterState itemsCapacityState
  rw [BitVec.add_zero]
  exact protect_word free unique s _ 40984 (items_slot v) linear

end Discv5.HandleMessage.RISCV64
