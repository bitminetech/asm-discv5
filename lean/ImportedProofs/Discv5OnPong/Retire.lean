import ImportedProofs.Discv5OnPong.Keep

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

open LookupAdvance (Unchanged lookupArea)
open RequestEnd (nodeAreaAt node_inside)

variable {code : Address → Prop}

theorem accepted_match {seq : Word} (ok : accept i = some (seq,j)) :
    i.id.length = 8 ∧ number i.query 1 = some seq ∧ matched i = some j := by
  by_cases full : i.id.length = 8
  · simp only [accept,if_neg (not_not.mpr full)] at ok
    cases a : number i.query 1 with
    | none => rw [a] at ok; contradiction
    | some x =>
      rw [a] at ok
      cases b : matched i with
      | none => rw [b] at ok; contradiction
      | some y =>
        rw [b] at ok
        cases ok
        exact ⟨full,rfl,rfl⟩
  · simp [accept,full] at ok

theorem retire_before (h : Supplied l i d m) (space : Space l d (reserve l code))
    (hit : matched i = some j) :
    ∃ r, RequestEnd.Before l (ending l i d j) (fun _ => d) d (borrow l code) r m := by
  obtain ⟨lt,used,kind,_⟩ := matched_valid hit
  have req := h.routing.slots j lt
  have purpose : (ending l i d j).purpose ≠ 1 := by change (2#8 : BitVec 8) ≠ 1; decide
  refine ⟨⟨j,lt⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,fun eq => False.elim (purpose eq)⟩,space,h.data,
    ⟨req.peer,h.routing.checks j lt used kind,fun eq => False.elim (purpose eq)⟩,?_,
    fun eq => False.elim (purpose eq),available_sorted i j,?_⟩
  · intro _ k hk
    exact h.routing.peers k hk
  · intro a
    have eq : marker m l a.val = (i.requests a.val).marker := (h.routing.slots _ a.isLt).marker
    rw [eq]
    exact available_mem i ⟨j,lt⟩ a

theorem after_queue (i : Input) (d : SendMessage.Input) :
    after i d = d ∨ (80 ≤ d.capacity - 24 - d.used ∧ after i d = {d with used := d.used+80}) := by
  unfold after publish
  cases observation i.query with
  | none => exact .inl rfl
  | some seen =>
    by_cases fits : 80 ≤ d.capacity - 24 - d.used
    · exact .inr ⟨fits,by simp [bind,Option.bind,Action.reference_fits fits]⟩
    · exact .inl (by simp [bind,Option.bind,Action.reference_short (Nat.lt_of_not_ge fits)])

theorem valid_after (v : l.Valid d) (i : Input) : l.Valid (after i d) := by
  rcases after_queue i d with no | ⟨fits,yes⟩
  · rw [no]; exact v
  rw [yes]
  have used := v.aligned.2
  exact {v with aligned := ⟨v.aligned.1,by change (d.used+80)%8 = 0; omega⟩,
                capacity := by change 24+(d.used+80) ≤ d.capacity; omega}

theorem space_after (s : Space l d code) (i : Input) : Space l (after i d) code :=
  {s with valid := valid_after s.valid i}

theorem routing_after (h : Routing l i d m) : Routing l i (after i d) m := by
  rcases after_queue i d with no | ⟨_,yes⟩
  · rw [no]; exact h
  rw [yes]
  exact {h with destination := fun seq j hit n ok =>
    ⟨(h.destination seq j hit n ok).peer,(h.destination seq j hit n ok).endpoint⟩}

end Discv5.OnPong
