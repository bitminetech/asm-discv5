import ImportedProofs.Discv5OnPong.Descriptor

namespace Discv5.OnPong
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


theorem Decoded.keep (h : Decoded m l a) (v : l.Valid d) (stable : SameBytes m n l.scratch) :
    Decoded n l a := by
  have head := stable.inside (header_in v)
  have table := stable.inside (table_in v)
  have data := table.inside (h.inside v)
  have pos := records_pos a
  have eq : n.read64 (header l) = m.read64 (header l) := head.first (by simp [hdr,atOffset])
  have cell (j : Nat) (fit : j < (shape a).records) :=
    data.inside (descriptor_in j fit data.valid)
  have count (j : Nat) (fit : j < (shape a).records) : counts l a n j = counts l a m j :=
    (cell j fit).word 24 (by simp)
  refine ⟨h.valid,(head.word 8 (by simp [hdr,atOffset])).trans h.offset,h.low,h.aligned,
    by rw [eq]; exact h.fits,by rw [eq]; exact h.capacity,
    (head.word 16 (by simp [hdr,atOffset])).trans h.count,
    (data.first (by change 8 ≤ 32*(shape a).records; omega)).trans h.list,
    (count 0 pos).trans h.root,widths_kept _ _ _ _ h.widths count h.valid.2,?_⟩
  intro r x hit
  obtain ⟨small,old⟩ := h.child r x hit
  exact ⟨small,old.keep v stable (stable.inside (h.field_in v (h.field_nonzero v hit)))⟩

theorem Decoded.scalar (h : Decoded m l a) (r : Word) (v : l.Valid d) :
    ItemUInt.ethlibReference (if field l a r = 0#64 then none else
      some ⟨m.read64 (field l a r),width m (field l a r),payload l m (field l a r)⟩) = number a r := by
  rw [number]
  cases hit : a.children[r.toNat]? with
  | none => rw [if_pos (show field l a r = 0#64 from field_missing l hit)]; rfl
  | some x =>
    obtain ⟨small,data⟩ := h.child r x hit
    exact data.result small (h.field_nonzero v hit)

end Discv5.OnPong
