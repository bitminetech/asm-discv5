import ImportedProofs.Discv5LookupAdvance.Frames

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Region)
open SendMessage (Within offset_within)
open NodesSend (nested)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Word → Prop}
  {m n : Memory} {q : Word}

def Outside (l : Layout) (q : Word) :=
  ¬ nested l q ∧ ¬ l.actions.Contains q

theorem text_outside (g : Space l d (loan l code)) (hit : loan l code q) :
    Outside l q :=
  ⟨(loan_region g hit).2,fun a => (g.text q hit).2 (.inr (.inr (.inr a)))⟩

theorem target_outside (g : Space l d (loan l code)) (k : Fin 4)
    (hit : (⟨(lookupArea l k).base,32⟩ : Region).Contains q) : Outside l q := by
  have state := (target_region g.valid k).2 q hit
  exact ⟨(data_region g (.inl state)).2.2,fun a => g.valid.stateActions q ⟨state,a⟩⟩

theorem context_outside (g : Space l d (loan l code))
    (hit : (⟨l.scratch.base+16,8⟩ : Region).Contains q) : Outside l q := by
  have area := g.scratch_inside (off := 16) (n := 8) (by decide) (by decide)
  have used := area.2 q hit
  exact ⟨(data_region g (.inr (.inl used))).2.2,fun a => g.valid.scratchActions q ⟨used,a⟩⟩

theorem ReadyDone.room (h : ReadyDone l i d code m) :
    l.actions.bytes = i.capacity ∧ 24+i.used ≤ i.capacity ∧ i.used % 8 = 0 := by
  rw [← h.cap,← h.used]
  exact ⟨h.space.valid.queue,h.space.valid.capacity,h.space.valid.aligned.2⟩

theorem ReadyDone.used_inside (h : ReadyDone l i d code m) :
    Within (usedArea l) l.actions := by
  have room := h.room
  exact offset_within (off := 16) (n := 8) h.space.valid.actions.1 (by omega) (by decide)

theorem ReadyDone.out_inside (h : ReadyDone l i d code m) (alloc : completion i ≠ none) :
    Within (outputArea l i) l.actions := by
  have room := h.room
  have fits : 24+i.used+56 ≤ i.capacity := Nat.le_of_not_gt (fun short => alloc (completion_short i short))
  exact offset_within (off := 24+i.used) (n := 56) h.space.valid.actions.1 (by omega) (by decide)

theorem publish_text (h : ReadyDone l i d code m) (done : Publication l i code m n) :
    ∀ q, loan l code q → n.read8 q = m.read8 q := by
  intro q hit
  have outside := text_outside h.space hit
  have area := (loan_region h.space hit).1
  unfold Publication at done
  cases result : completion i with
  | none =>
    rw [result] at done
    exact done q area outside.1
  | some record =>
    rw [result] at done
    have output := h.out_inside (by rw [result]; simp)
    exact done.2 q area outside.1 (fun v => outside.2 (output.2 q v))
      (fun v => outside.2 (h.used_inside.2 q v))

theorem context_room (v : l.Valid d) :
    l.scratch.base.toNat+24 ≤ 2^64 ∧ (l.scratch.base+16#64).toNat % 8 = 0 := by
  have room := v.room
  have bound : l.scratch.base.toNat + l.scratch.bytes ≤ 2^64 := v.scratch.1
  have aligned := v.scratch.2
  rw [BitVec.toNat_add,show (16#64).toNat = 16 by rfl,Nat.mod_eq_of_lt (show l.scratch.base.toNat+16 < 2^64 by omega)]
  omega

end Discv5.LookupAdvance
