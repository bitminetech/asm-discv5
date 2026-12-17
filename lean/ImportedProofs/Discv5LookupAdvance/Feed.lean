import ImportedProofs.Discv5LookupAdvance.Space

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open RequestStart (Args Allocated Outcome)
open NodesPack (after)

structure Feed where
  transport : SendMessage.Input
  counter : Word
  sequence : Word

abbrev Orders := List (Nat × Attempt)

def slot (pos : Nat) : Fin 16 := ⟨pos%16,Nat.mod_lt _ (by decide)⟩

theorem slot_val (j : Fin 16) : slot j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

def requestArgs (l : Layout) (i : Input) (pos : Nat) (t : Attempt) : Args :=
  ⟨(candidateArea l i.lookup (slot pos)).base,t.kind,t.count,t.distances⟩

def initialFeed (l : Layout) (m : Memory) (d : SendMessage.Input) : Feed :=
  ⟨d,m.read64 (l.state+176),m.read64 (l.state+104)⟩

def advanceFeed (l : Layout) (i : Input) (peers : Peers) (s : Feed) (item : Nat × Attempt) : Feed :=
  let a := requestArgs l i item.1 item.2
  let d := destination s.transport (peers (slot item.1))
  match item.2.allocated with
  | none => {s with transport := d}
  | some _ =>
    let wire := a.message (s.counter+1) s.sequence
    ⟨after (wire.packet d),s.counter+1,s.sequence⟩

def feed (l : Layout) (i : Input) (peers : Peers) (m : Memory) (d : SendMessage.Input)
    (prior : Orders) : Feed :=
  prior.foldl (advanceFeed l i peers) (initialFeed l m d)

def recipient (l : Layout) (i : Input) (peers : Peers) (m : Memory) (d : SendMessage.Input)
    (prior : Orders) (pos : Nat) : SendMessage.Input :=
  destination (feed l i peers m d prior).transport (peers (slot pos))

def Current (l : Layout) (m : Memory) (s : Feed) :=
  m.read64 (l.state+176) = s.counter ∧ m.read64 (l.state+104) = s.sequence

variable {l : Layout} {i : Input} {peers : Peers} {code : Word → Prop}
  {m n t : Memory} {d : SendMessage.Input} {a : Args} {j : Fin 32}
  {s : Feed} {k : Fin 4} {r : Fin 16} {c : Candidate} {p : Progress}

theorem request_args :
    requestArgs l i r.val (attempt i c p.free.head?) =
    args l i.lookup r (LookupDistances.reference i.target c.peer.id) := by
  rw [requestArgs,slot_val]
  rfl

theorem allocated_epoch (out : Allocated l a d code j m n) :
    n.read64 (l.state+104) = m.read64 (l.state+104) := by
  obtain ⟨u,snap,started⟩ := out.sent
  obtain ⟨v,w,installed,delivered⟩ := started.emitted
  have g := snap.entry.space
  have inner : Space (selectSlot l j) (RequestStart.packet l a d u) code :=
    (g.selected j).packet (RequestStart.message_valid snap.entry.ok)
  have before := (save_stable g snap.save).state.inside (seq_inside g.valid)
  have kept := (installed.changed.protected g).field g.valid
    (off := 104) (count := 8) (by decide) (by decide)
  exact (before.trans (kept.trans (delivered.epoch inner))).first (Nat.le_refl 8)

theorem Current.stable (h : Current l m s) (same : Unchanged l m n) (v : l.Valid d) :
    Current l n s := by
  have st := same.state v
  exact ⟨((st.inside (counter_inside v)).first (Nat.le_refl 8)).trans h.1,
    ((st.inside (seq_inside v)).first (Nat.le_refl 8)).trans h.2⟩

theorem Current.lookup (h : Current l m s) (change : LookupEdit l code k m n) (g : Space l d code) :
    Current l n s := by
  have seq : PacketEncode.SameBytes m n (sequence l) := change.field g (by decide) (by decide)
  have id : PacketEncode.SameBytes m n (requestCounter l) := change.field g (by decide) (by decide)
  exact ⟨(id.first (Nat.le_refl 8)).trans h.1,(seq.first (Nat.le_refl 8)).trans h.2⟩

end Discv5.LookupAdvance
