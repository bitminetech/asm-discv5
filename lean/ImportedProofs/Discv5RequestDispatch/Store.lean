import ImportedProofs.Discv5RequestDispatch.Edit

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

open Reply (footprint)
open Bucket.ARM64 (wordBytes read64_bytes packed_wordBytes)
open Copy.ARM64 (readBytes readBytes_length)

structure Store (l : Layout) (code : Address → Prop) (m n : Memory) (a : Word)
    (width : Nat) (value : Word) : Prop where
  written : ∀ k < width, n.read8 (a+BitVec.ofNat 64 k) = value.extractLsb' (8*k) 8
  outside : ∀ q, footprint l code q → (∀ k < width, q ≠ a+BitVec.ofNat 64 k) →
    n.read8 q = m.read8 q

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t : Memory}
  {a b v : Word} {width : Nat} {r : Region}

theorem get_word (h : ∀ k < 8, m.read8 (a+BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8) :
    m.read64 a = v := by
  have bytes : readBytes m a 8 = wordBytes v := by
    apply List.ext_getElem
    · rw [readBytes_length]; rfl
    intro k hk _
    rw [readBytes_length] at hk
    rw [Reply.read_index _ _ _ _ hk,h k hk]
    have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [read64_bytes,bytes,packed_wordBytes]

theorem Store.word (h : Store l code m n a 8 v) : n.read64 a = v := get_word h.written

theorem Store.octet (h : Store l code m n a 1 v) : n.read8 a = v.setWidth 8 := by
  have eq := h.written 0 (by decide)
  rw [BitVec.add_zero] at eq
  exact eq

theorem mem_byte (valid : r.Valid) {j : Nat} (lt : j < r.bytes) :
    r.Contains (r.base+BitVec.ofNat 64 j) := by
  unfold Region.Valid at valid
  rw [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Store.edit (h : Store l code m n a width v) (valid : (⟨a,width⟩ : Region).Valid) :
    Edit l code ⟨a,width⟩ m n := by
  intro q area _ miss
  apply h.outside q area
  intro k hk eq
  subst q
  exact miss (mem_byte valid hk)

theorem low_bits (v : Word) (n off : Nat) (fit : off+8 ≤ n) :
    (v.setWidth n).extractLsb' off 8 = v.extractLsb' off 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj,show off+j < n by omega]

theorem mask_bits (v mask : Word) (off : Nat)
    (set : ∀ j : Fin 8, mask.getLsbD (off+j.val) = true) :
    (v &&& mask).extractLsb' off 8 = v.extractLsb' off 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have on : mask.getLsbD (off+j) = true := set ⟨j,hj⟩
  simp [hj,on]

end Discv5.RequestDispatch
