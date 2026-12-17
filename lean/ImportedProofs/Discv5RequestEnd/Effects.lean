import ImportedProofs.Discv5RequestEnd.Release

namespace Discv5.RequestEnd
open RequestDispatch
open SendMessage (Layout Within offset_within offsets_apart)
open Crypto.Baseline (Address Region)
open LookupAdvance (StateAt Identified Peers LookupEdit lookupArea candidateArea lookup_inside
  Header Remaining flagArea nodeArea headArea flag_in node_in head_in flag_base Unchanged)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Peers} {d : SendMessage.Input}
  {m n t : Memory} {code : Address → Prop} {j : Fin 16} {k : Fin 4}

open LookupStart (reserve borrow)
variable {q a v : Address} {xs ys : List Store}

/-- Apply the reference stores in program order, byte by byte. -/
def effect (q : Address) (old : Byte) : Store → Byte
  | .byte a b => if q = a then b else old
  | .word a w =>
    let k := (q-a).toNat
    if k < 8 then w.extractLsb' (8*k) 8 else old

def Writes (l : Layout) (m n : Memory) (xs : List Store) :=
  ∀ q, Reply.Data l q → n.read8 q = xs.foldl (effect q) (m.read8 q)

theorem Writes.append (left : Writes l m n xs) (right : Writes l n t ys) :
    Writes l m t (xs ++ ys) := by
  intro q data
  rw [List.foldl_append,← left q data,right q data]

theorem Writes.keep (left : Writes l m n xs) (right : Unchanged l n t) :
    Writes l m t xs := fun q data => (right q data).trans (left q data)

theorem Writes.pre (left : Unchanged l m n) (right : Writes l n t xs) :
    Writes l m t xs := by
  intro q data
  rw [right q data,left q data]

theorem write_byte (g : Space l d code) (h : RequestDispatch.Store l code m n a 1 v) :
    Writes l m n [.byte a (v.setWidth 8)] := by
  intro q data
  change n.read8 q = if q = a then v.setWidth 8 else m.read8 q
  split
  · rename_i eq
    subst q
    exact h.octet
  · rename_i ne
    apply h.outside q (g.data data).1
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [BitVec.add_zero]
    exact ne

theorem write_word (g : Space l d code) (h : RequestDispatch.Store l code m n a 8 v) :
    Writes l m n [.word a v] := by
  intro q data
  change n.read8 q = if (q-a).toNat < 8 then v.extractLsb' (8*(q-a).toNat) 8 else m.read8 q
  split
  · rename_i fit
    have value := h.written (q-a).toNat fit
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm a,BitVec.sub_add_cancel] at value
    exact value
  · rename_i outside
    apply h.outside q (g.data data).1
    intro k hk eq
    rw [eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at outside
    exact outside hk

structure Launch (l : Layout) (a : LookupAdvance.Input) (book : Peers)
    (d : SendMessage.Input) (code : Address → Prop) (m : Memory) : Prop where
  valid : a.Valid
  active : a.active ≠ 0
  state : StateAt l d (reserve l code) a.free m
  records : Remaining l a book 0 m
  cap : d.capacity = a.capacity
  used : d.used = a.used

theorem Launch.keep {a : LookupAdvance.Input} (h : Launch l a book d code m)
    (same : Unchanged l m n) : Launch l a book d code n :=
  ⟨h.valid,h.active,same.next h.state,
    h.records.keep ((same.state h.state.space.valid).inside (lookup_inside h.state.space.valid _)),
    h.cap,h.used⟩

theorem Released.launch {r : Fin 32} (h : Released l i book d code r m)
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0) :
    Launch l i.lookup book d code m :=
  ⟨h.layout.valid purpose active,active,h.state,(h.lookup purpose).live active,
    h.layout.capacity,h.layout.used⟩

theorem Released.answer {r : Fin 32} (h : Released l i book d code r m)
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (w : Answered l (reserve l code) i j m n) :
    Writes l m n [reply i j.val] ∧ Launch l (updated i j.val) book d code n := by
  have ready := h.launch purpose active
  refine ⟨?_,update_valid _ _ ready.valid,active,w.state ready.state,
    w.next h.state.space ready.records,ready.cap,ready.used⟩
  rw [reply,h.layout.lookup,← LookupAdvance.candidate_address]
  exact write_word h.state.space w

inductive Outcome (l : Layout) (book : Peers) (d : SendMessage.Input)
    (code : Address → Prop) (m t : Memory) : Result → Prop where
  | direct {xs} (written : Writes l m t xs) : Outcome l book d code m t ⟨xs,none⟩
  | advanced {xs a n} (written : Writes l m n xs) (ready : Launch l a book d code n)
      (progress : LookupAdvance.Outcome l a book d (borrow l code) n t (LookupAdvance.reference a)) :
      Outcome l book d code m t ⟨xs,some a⟩

end Discv5.RequestEnd
