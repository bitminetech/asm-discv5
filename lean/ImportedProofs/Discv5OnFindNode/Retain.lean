import ImportedProofs.Discv5OnFindNode.Descriptor

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

theorem widths_kept (a b : Nat → Word) (spans : List Nat) (j : Nat)
    (data : EncodedTail a j spans)
    (eq : ∀ k < j + spans.sum, b k = a k)
    (pos : ∀ x ∈ spans, 0 < x) :
    EncodedTail b j spans := by
  induction spans generalizing j with
  | nil => trivial
  | cons x xs ih =>
    rw [List.sum_cons] at eq
    have hx := pos x List.mem_cons_self
    exact ⟨(eq j (by omega)).trans data.1,ih _ data.2 (fun k hk => eq k (by omega))
      (fun z hz => pos z (List.mem_cons_of_mem _ hz))⟩


theorem Decoded.keep (h : Decoded m l a) (v : l.Valid d) (stable : Preserved l m n) :
    Decoded n l a := by
  have head := stable.work v (off := 23776) (size := 24)
    (by have := v.room; omega) (by decide) (.inr (by decide))
  have table : SameBytes m n (itemsArea l) :=
    stable.work v (by have := v.room; omega) (by decide) (.inr (by decide))
  have data := table.inside (h.inside v)
  have pos := records_pos a
  have eq : n.read64 (header l) = m.read64 (header l) := head.first (by simp [atOffset])
  have cell (j : Nat) (fit : j < (shape a).records) :=
    data.inside (descriptor_in j fit data.valid)
  have count (j : Nat) (fit : j < (shape a).records) : counts l a n j = counts l a m j :=
    (cell j fit).word 24 (by simp)
  refine ⟨h.valid,(head.word 8 (by simp [atOffset])).trans h.offset,h.low,h.aligned,
    by rw [eq]; exact h.fits,by rw [eq]; exact h.capacity,
    (head.word 16 (by simp [atOffset])).trans h.count,
    (data.first (by change 8 ≤ 32*(shape a).records; omega)).trans h.list,
    (count 0 pos).trans h.root,widths_kept _ _ _ _ h.widths count h.valid.2,?_,?_,?_⟩
  · intro x hit
    have fit : first a < (shape a).records := by have := first_bounds hit; have := subtree_pos x; omega
    apply Eq.trans _ (h.kind x hit)
    rw [field_hit l hit]
    exact (cell _ fit).first (by simp)
  · intro xs hit
    have fit : first a < (shape a).records := by
      have bound := limit_bound hit
      rw [limit_eq hit] at bound
      omega
    exact (count _ fit).trans (h.span _ hit)
  · intro j x child
    have bounds := child_bounds child
    have fit : j < (shape a).records := Nat.lt_of_lt_of_le bounds.1 bounds.2.2
    have old := h.child j x child
    exact ⟨(count _ fit).trans old.1,old.2.keep v stable (cell _ fit)⟩

theorem location_eq (l : Layout) (a : Query) (j : Nat) :
    location l a j = origin l a + (BitVec.ofNat 64 j <<< 5) := by
  rw [location,recordAddress,Reference.MsgField.recordSize,Nat.mul_comm,BitVec.ofNat_mul,
    BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem record_index (l : Layout) (a : Query) (j : Nat) (fit : j ≤ 1280) :
    (location l a j - origin l a) >>> 5 = BitVec.ofNat 64 j := by
  rw [location,recordAddress,BitVec.add_comm,BitVec.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  change (32*j % 2^64) / 32 = j % 2^64
  omega

theorem field_index (l : Layout) {a : Query} (valid : (shape a).Valid)
    (hit : a.children[1]? = some x) :
    (field l a - origin l a) >>> 5 = BitVec.ofNat 64 (first a) := by
  rw [field_hit l hit]
  have hi : (shape a).records ≤ 1280 := valid.1
  exact record_index l a _ (by have := first_bounds hit; omega)

theorem Decoded.location_aligned (h : Decoded m l a) (v : l.Valid d)
    (fit : j < (shape a).records) : (location l a j).toNat % 8 = 0 := by
  rw [h.location_nat v fit,h.origin_nat v]
  have align := v.scratch.2
  have := h.aligned
  omega

theorem Child.small (ok : WellFormed l i) (child : Child i.query j x) :
    (describe x).payload.length ≤ 1280 := by
  obtain ⟨left,right,all,_⟩ := child
  exact ok.bounded _ all x (by simp)

end Discv5.OnFindNode
