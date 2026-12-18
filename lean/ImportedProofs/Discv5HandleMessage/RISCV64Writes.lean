import ImportedProofs.Discv5HandleMessage.BufferPath
import ImportedProofs.Discv5OnPong.RISCV64Edit
import ImportedProofs.Discv5HandleMessage.RISCV64Transfer

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 600000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open PacketEncode (SameBytes)
variable {m : Arm64.Memory} {n : Nat}

open Discv5.Bucket.RISCV64 (patchWord patch_word_outside)
open OnPong.RISCV64 (Contiguous read_patch)

structure WordMap (p : Placement) (l : Layout) (q : Address) : Prop where
  linear : Contiguous p q
  separate : ∀ z, l.scratch.Contains z → ∀ j < 8,
    p.physical z = p.physical (q+BitVec.ofNat 64 j) → z = q+BitVec.ofNat 64 j

theorem word_map {code : Address → Prop} {q : Address}
    (unique : Reply.RISCV64.Unique p l code) (linear : Contiguous p q)
    (area : SendMessage.Within ⟨q,8⟩ l.scratch) : WordMap p l q := by
  refine ⟨linear,?_⟩
  intro z hit j hj eq
  have inside := area.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ area.1 j hj)
  exact unique z _ (.inr (.inr (.inr (.inr (.inl hit)))))
    (.inr (.inr (.inr (.inr (.inl inside))))) eq

theorem put_word (s : Machine) (q w : Word) (map : WordMap p l q) :
    Put l q w (ramView p s) (ramView p (patchWord s (p.physical q) w)) := by
  refine ⟨read_patch _ _ _ _ map.linear,?_⟩
  intro z hit miss
  have ne : ∀ j < 8, p.physical z ≠ p.physical q + BitVec.ofNat 64 j :=
    fun j hj eq => miss ⟨j,hj,map.separate z hit j hj (eq.trans (map.linear j hj).symm)⟩
  exact congrArg (fun b : Option (BitVec 8) => b.getD 0)
    (patch_word_outside (s := s) (value := w) ne)

theorem fill_agrees (src count : Address)
    (prior : SameBytes m (ramView p s) l.scratch)
    (length : WordMap p l ((encodedArea l).base+16#64)) (cap : WordMap p l (encodedArea l).base)
    (off : WordMap p l ((encodedArea l).base+8#64)) :
    SameBytes (stage l m n) (ramView p (fillState p base (encodedArea l).base (BitVec.ofNat 64 n) src count s)) l.scratch := by
  let q := (encodedArea l).base
  let t := patchWord s (p.physical (q+16#64)) (BitVec.ofNat 64 n)
  let u := patchWord t (p.physical q) 1304
  have a := (put_word s _ (BitVec.ofNat 64 n) length).agrees prior
  have b := (put_word t _ 1304 cap).agrees a
  have c := (put_word u _ 24 off).agrees b
  unfold fillState bodyCapacityState
  rw [BitVec.add_zero]
  exact c

theorem blank_agrees (prior : SameBytes m (ramView p s) l.scratch)
    (length : WordMap p l (l.scratch.base+72#64)) (zero : WordMap p l (l.scratch.base+64#64)) :
    SameBytes (clear l m n) (ramView p (blankState p base l.scratch.base (BitVec.ofNat 64 n) s)) l.scratch := by
  let t := patchWord s (p.physical (l.scratch.base+72#64)) (BitVec.ofNat 64 n)
  have a := (put_word s _ (BitVec.ofNat 64 n) length).agrees prior
  exact (put_word t _ 0 zero).agrees a

theorem enter_agrees (prior : SameBytes (copied l m body) (ramView p s) l.scratch)
    (map : WordMap p l (OnPong.itemsArea l).base) :
    SameBytes (staged l m body) (ramView p (enterState p base l s)) l.scratch := by
  unfold enterState itemsCapacityState
  rw [BitVec.add_zero]
  exact (put_word s _ 40984 map).agrees prior

end Discv5.HandleMessage.RISCV64
