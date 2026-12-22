import ImportedProofs.Secp256k1Sign.WhoEmptyLookupX86_64

namespace Discv5.OnWhoareyou.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)
open Discv5.Baseline (Address Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5800000

open RequestFind.X86_64 (stack table slotData slotAddress request needle)
open Discv5.OnWhoareyou.Empty (input)

theorem low (q : Address) (h : held (input .x86_64) q ∨ (input .x86_64).layout.actions.Contains q) :
    q.toNat < 526336 := by
  change ((65536 ≤ q.toNat ∧ q.toNat < 65536 + 245392) ∨
    (393216 ≤ q.toNat ∧ q.toNat < 393216 + 65536)) ∨
    (524288 ≤ q.toNat ∧ q.toNat < 524288 + 2048) at h
  omega

theorem search : SearchView (input .x86_64) (slotData entered) (RequestFind.X86_64.request entered) := by
  have addr (j : Nat) :
      slotAddress (table entered) j = OnWhoareyou.request (input .x86_64) j := by
    rw [← slot_offset,slotAddress,table_address]
    rfl
  have small (j k : Nat) (hj : j < 32) (hk : k < 152) :
      (OnWhoareyou.request (input .x86_64) j + BitVec.ofNat 64 k).toNat < 526336 := by
    change (65536#64 + BitVec.ofNat 64 (233136 + 152*j) + BitVec.ofNat 64 k).toNat < 526336
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add,BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  constructor
  · intro j hj
    simp only [slotData,addr]
    exact initial _ (small j 124 hj (by decide))
  · intro j hj k hk
    simp only [slotData,addr]
    change entered.mem.read (_ + BitVec.ofNat 64 112 + BitVec.ofNat 64 k) = _
    apply initial
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    change k < 12 at hk
    exact small j _ hj (by omega)
  · intro k hk
    rw [RequestFind.X86_64.request,needle,shape.2.2.2.2.1]
    change k < 12 at hk
    apply initial
    change (393368#64 + BitVec.ofNat 64 k).toNat < 526336
    rw [index (b := 393368) (j := k) (by omega)]
    omega

theorem opening : Opening authority .linuxNode cpu (input .x86_64) := by
  refine ⟨⟨rfl,target_ok,rfl,entry,context_word,search⟩,(Empty.conditions _).space.valid,
    Empty.valid _,?_,?_,by decide +kernel⟩
  · intro q h
    have lt := low q h
    refine ⟨(away _ (.inl lt)).1,?_,?_⟩
    · change 8 ≤ (q - 917512#64).toNat
      rw [BitVec.toNat_sub,show (917512#64).toNat = 917512 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    · change ¬(stack entered).Contains q
      rw [stack,shape.2.2.1]
      exact fun mem => (show 917448 ≤ q.toNat from mem.1).not_gt (by omega)
  · intro q h
    exact data q (low q h)

end Discv5.OnWhoareyou.X86_64.Example
