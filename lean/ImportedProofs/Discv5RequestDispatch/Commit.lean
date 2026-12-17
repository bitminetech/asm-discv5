import ImportedProofs.Discv5RequestDispatch.Deposit
import ImportedProofs.Discv5RequestDispatch.Patch

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t u : Memory} {j : Fin 32}

def nonceAt (i : Input) (k : Nat) :=
  if h : k < (reference i).nonce.toList.length then (reference i).nonce.toList[k].toBitVec else 0#8

theorem Deposited.prepend (h : Deposited l i j code n t u) (g : Space l i code)
    (stable : Reply.Stable l m n) (loan : ∀ q, Reply.loan l code q → n.read8 q = m.read8 q) :
    Deposited l i j code m t u :=
  ⟨h.sent.prepend g stable loan,h.stored,h.change,h.next,
    fun q hit => (h.text q hit).trans (loan q hit)⟩

theorem Deposited.value (h : Deposited l i j code m n t) (k : Nat) (hk : k < 12) :
    t.read8 ((record l j.val).base+112+BitVec.ofNat 64 k) = nonceAt i k := by
  have lt : k < (reference i).nonce.toList.length := by simpa using hk
  rw [nonceAt,dif_pos lt]
  exact h.stored k lt

theorem Deposited.frame (h : Deposited l i j code m n t) (g : Space l i code) :
    Edit l code (record l j.val) n t :=
  h.change.enlarge (challenge_within g.valid j)

theorem Deposited.counter (h : Deposited l i j code m n t) (g : Space l i code) :
    SameBytes m t (requestCounter l) := h.sent.counter.trans ((h.frame g).counter g)

theorem Deposited.epoch (h : Deposited l i j code m n t) (g : Space l i code) :
    SameBytes m t (sequence l) := h.sent.epoch.trans ((h.frame g).epoch g)

theorem Deposited.keep (h : Deposited l i j code m n t) (g : Space l i code)
    {k : Nat} (fit : k < 152) (gap : k < 112 ∨ 124 ≤ k) :
    t.read8 (cell l j k) = m.read8 (cell l j k) := by
  have sub := record_inside g.valid j.isLt
  have a := g.data (.inl (sub.2 _ (mem_byte sub.1 (j := k) fit)))
  have before := h.sent.stable.inside (inside_table g.valid j.isLt)
  refine (h.change _ a.1 a.2.2 ?_).trans (before.octet k fit)
  have addr := offset_nat sub.1 (off := 112) (n := 12) (by change 112+12 ≤ 152; decide) (by decide)
  have cnt : (record l j.val).base.toNat+152 ≤ 2^64 := sub.1
  rw [Region.Contains,challenge,addr]
  change ¬ (_ ≤ ((record l j.val).base+BitVec.ofNat 64 k).toNat ∧ _ < _ + 12)
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

end Discv5.RequestDispatch
