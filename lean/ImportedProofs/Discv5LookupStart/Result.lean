import ImportedProofs.Discv5LookupStart.Under

namespace Discv5.LookupStart
open RequestDispatch
open SendMessage (Layout Within offset_within)
open Crypto.Baseline (Address Region)
open LookupAdvance (Identified Peers StateAt LookupEdit lookupArea candidateArea lookup_inside)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

open LookupAdvance (targetByte Unchanged)
open NodesSend (nested)

abbrev footprint (l : Layout) (code : Address → Prop) := Reply.footprint l (reserve l code)

def outputArea (l : Layout) (i : Input) : Region :=
  ⟨l.actions.base + BitVec.ofNat 64 (24+i.used),56⟩

def usedArea (l : Layout) : Region := ⟨l.actions.base+16,8⟩

def completion (i : Input) :=
  EmitDone.reference i.capacity i.used (targetByte i.target) 0

structure Published (l : Layout) (i : Input) (r : EmitDone.Record) (t : Memory) : Prop where
  used : t.read64 (usedArea l).base = BitVec.ofNat 64 r.reservation.usedAfter
  header : ∀ j < 16, t.read8 ((outputArea l i).base+BitVec.ofNat 64 j) = r.reservation.byte j
  target : ∀ j < 32, t.read8 ((outputArea l i).base+16+BitVec.ofNat 64 j) = r.target j
  found : t.read64 ((outputArea l i).base+48) = r.found

def Publication (l : Layout) (i : Input) (code : Address → Prop) (m n : Memory) :=
  match completion i with
  | none => ∀ q, footprint l code q → ¬ Below l q → n.read8 q = m.read8 q
  | some r => Published l i r n ∧
      ∀ q, footprint l code q → ¬ Below l q → ¬(outputArea l i).Contains q →
        ¬(usedArea l).Contains q → n.read8 q = m.read8 q

structure ReadyDone (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (src : Address) (m : Memory) : Prop where
  bounds : Bounds l code
  space : Space l d (reserve l code)
  core : Core m l d
  target : Identified m src i.target
  cap : d.capacity = i.capacity
  used : d.used = i.used

def Outside (l : Layout) (q : Address) := ¬ Below l q ∧ ¬ l.actions.Contains q

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input}
  {code : Address → Prop} {m n : Memory} {q src : Address}

theorem text_outside (e : Bounds l code) (g : Space l d (reserve l code))
    (hit : borrow l code q) : Outside l q :=
  ⟨fun h => h.separate e g (.inl hit),fun a => (g.text q (.inl hit)).2 (.inr (.inr (.inr a)))⟩

theorem target_outside (e : Bounds l code) (g : Space l d (reserve l code))
    (source : Source l src code) (hit : (⟨src,32⟩ : Region).Contains q) : Outside l q := by
  rcases source.input q hit with b | b
  · exact ⟨fun h => h.separate e g (.inr (.inl b)),fun a => g.valid.stateActions q ⟨b,a⟩⟩
  · exact text_outside e g (.inl b)

theorem context_outside (e : Bounds l code) (g : Space l d (reserve l code))
    (hit : (⟨l.scratch.base+16,8⟩ : Region).Contains q) : Outside l q := by
  have b := (g.scratch_inside (off := 16) (n := 8) (by decide) (by decide)).2 q hit
  exact ⟨fun h => h.separate e g (.inr (.inr (.inl b))),fun a => g.valid.scratchActions q ⟨b,a⟩⟩

theorem ReadyDone.room (h : ReadyDone l i d code src m) :
    l.actions.bytes = i.capacity ∧ 24+i.used ≤ i.capacity ∧ i.used % 8 = 0 := by
  rw [← h.cap,← h.used]
  exact ⟨h.space.valid.queue,h.space.valid.capacity,h.space.valid.aligned.2⟩

theorem ReadyDone.used_inside (h : ReadyDone l i d code src m) :
    Within (usedArea l) l.actions := by
  have room := h.room
  exact offset_within (off := 16) (n := 8) h.space.valid.actions.1 (by omega) (by decide)

theorem ReadyDone.out_inside (h : ReadyDone l i d code src m) (alloc : completion i ≠ none) :
    Within (outputArea l i) l.actions := by
  have room := h.room
  have fits : 24+i.used+56 ≤ i.capacity := Nat.le_of_not_gt (fun short => alloc (LookupAdvance.completion_short (lookup i 0) short))
  exact offset_within (off := 24+i.used) (n := 56) h.space.valid.actions.1 (by omega) (by decide)

theorem publish_text (h : ReadyDone l i d code src m) (done : Publication l i code m n) :
    ∀ q, borrow l code q → n.read8 q = m.read8 q := by
  intro q hit
  have outside := text_outside h.bounds h.space hit
  have area := (show footprint l code q from .inl (.inl hit))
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

inductive Outcome (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input)
    (code : Address → Prop) (initial t : Memory) : Result → Prop where
  | full {u} (stable : Unchanged l initial u) (published : Publication l i code u t) :
      Outcome l i book d code initial t (.full (completion i))
  | started {k u} (frame : Mutation l (lookupArea l k) initial u)
      (seeded : Scanned l i book d (reserve l code) k NodeFind.slotCount u)
      (progress : LookupAdvance.Outcome l (lookup i k) (recipients i book d) d (borrow l code)
        u t (LookupAdvance.reference (lookup i k))) :
      Outcome l i book d code initial t (.started (lookup i k) (LookupAdvance.reference (lookup i k)))

end Discv5.LookupStart
