import ImportedProofs.Discv5LookupStart.Mutation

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

open LookupAdvance (outer loan Envelope Unchanged)
open Reply (upper)
open NodesSend (level nested)

def top (l : Layout) : Address := (outer l).base + BitVec.ofNat 64 (outer l).bytes

def own (l : Layout) : Region := ⟨top l,
  match l.isa with | .arm64 => 96 | .x86_64 => 64 | .riscv64 => 112⟩

def borrow (l : Layout) (code : Address → Prop) (q : Address) :=
  code q ∨ (own l).Contains q

abbrev reserve (l : Layout) (code : Address → Prop) := loan l (borrow l code)

def SaveFrame (l : Layout) (code : Address → Prop) (m t : Memory) :=
  ∀ q, Reply.footprint l (reserve l code) q → ¬ (own l).Contains q → t.read8 q = m.read8 q

structure Bounds (l : Layout) (code : Address → Prop) : Prop where
  child : Envelope l (borrow l code)
  room : (outer l).base.toNat + (outer l).bytes + (own l).bytes ≤ 2^64
  separate : ∀ q, code q → ¬ (own l).Contains q

/-- Timer refresh uses the local node ID. The event path borrows the
    target bytes read-only alongside the program image. -/
structure Source (l : Layout) (q : Address) (code : Address → Prop) : Prop where
  valid : (⟨q,32⟩ : Region).Valid
  input : ∀ a, (⟨q,32⟩ : Region).Contains a → l.stateArea.Contains a ∨ code a
  apart : ∀ k, (⟨q,32⟩ : Region).Disjoint (lookupArea l k)

structure Before (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input)
    (code : Address → Prop) (src : Address) (m : Memory) : Prop where
  state : StateAt l d (reserve l code) i.free m
  table : Table l i book m
  target : Identified m src i.target
  flags : ∀ k, m.read64 ((lookupArea l k).base+32) = i.active k

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input}
  {m t : Memory} {src q : Address} {code : Address → Prop} {k : Fin 4}

theorem Bounds.top_nat (g : Bounds l code) :
    (top l).toNat = l.sp.toNat + (upper l).bytes + l.linkBytes + (outer l).bytes := by
  have hi := g.child.top
  have room := g.room
  have pos : 0 < (own l).bytes := by unfold own; cases l.isa <;> simp
  have low : (outer l).base.toNat = l.sp.toNat + (upper l).bytes + l.linkBytes := by
    change (level l + BitVec.ofNat 64 l.linkBytes).toNat = _
    have := LookupAdvance.outer_pos l
    rw [BitVec.toNat_add,g.child.level_nat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [top,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),low]

theorem Bounds.valid (g : Bounds l code) : (own l).Valid := by
  change (top l).toNat + (own l).bytes ≤ 2^64
  have h := g.room
  have pos : 0 < (own l).bytes := by unfold own; cases l.isa <;> simp
  rw [top,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact h

theorem SaveFrame.same (h : SaveFrame l code m t) (g : Space l d (reserve l code)) :
    Unchanged l m t := by
  intro a hit
  exact h a (g.data hit).1 fun bad => (g.text a (.inl (.inr bad))).2 (.inr hit)

theorem SaveFrame.keep (h : SaveFrame l code m t) (g : Bounds l code) :
    ∀ a, code a → t.read8 a = m.read8 a :=
  fun a b => h a (.inl (.inl (.inl b))) (g.separate a b)

theorem Before.save (s : Before l i book d code src m) (g : Bounds l code)
    (source : Source l src code) (h : SaveFrame l code m t) :
    Before l i book d code src t := by
  have same := h.same s.state.space
  have v := s.state.space.valid
  refine ⟨same.next s.state,s.table.same v same,?_,?_⟩
  · intro j hj
    apply Eq.trans _ (s.target j hj)
    rcases source.input _ (mem_byte source.valid hj) with state | text
    · exact same _ (.inl state)
    · exact h.keep g _ text
  · intro r
    exact (((same.state v).inside (lookup_inside v r)).word 32
      (by change 32+8 ≤ 1848; decide)).trans (s.flags r)

end Discv5.LookupStart
