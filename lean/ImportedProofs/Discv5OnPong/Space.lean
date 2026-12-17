import ImportedProofs.Discv5OnPong.Match
import ImportedProofs.Discv5RequestEnd.Release
import ImportedProofs.Discv5RequestStart.Result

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

open LookupAdvance (Unchanged)

abbrev outer := LookupStart.own

def top (l : Layout) : Address := (outer l).base + BitVec.ofNat 64 (outer l).bytes

def own (l : Layout) : Region := ⟨top l,
  match l.isa with | .arm64 => 96 | .x86_64 => 80 | .riscv64 => 112⟩

def borrow (l : Layout) (code : Address → Prop) (q : Address) := code q ∨ (own l).Contains q

abbrev reserve (l : Layout) (code : Address → Prop) :=
  LookupStart.reserve l (borrow l code)

def footprint (l : Layout) (code : Address → Prop) := Reply.footprint l (reserve l code)

def SaveFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ (own l).Contains q → n.read8 q = m.read8 q

structure Bounds (l : Layout) (code : Address → Prop) : Prop where
  child : LookupStart.Bounds l (borrow l code)
  apart : ∀ q, borrow l code q → ¬ Reply.Data l q
  room : (outer l).base.toNat + (outer l).bytes + (own l).bytes ≤ 2^64
  separate : ∀ q, code q → ¬ (own l).Contains q

variable {code : Address → Prop}

theorem Bounds.top_nat (g : Bounds l code) :
    (top l).toNat = (outer l).base.toNat + (outer l).bytes := by
  have h := g.room
  have pos : 0 < (own l).bytes := by unfold own; cases l.isa <;> simp
  rw [top,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Bounds.valid (g : Bounds l code) : (own l).Valid := by
  change (top l).toNat + (own l).bytes ≤ 2^64
  rw [g.top_nat]
  exact g.room

theorem Bounds.held (g : Bounds l code) (hit : borrow l code q) :
    footprint l code q ∧ ¬ (outer l).Contains q ∧ ¬ (LookupAdvance.outer l).Contains q ∧ ¬ Reply.Data l q :=
  ⟨.inl (.inl (.inl hit)),g.child.separate q hit,g.child.child.separate q (.inl hit),g.apart q hit⟩

theorem Bounds.text (g : Bounds l code) (hit : code q) :
    footprint l code q ∧ ¬ (own l).Contains q ∧ ¬ Reply.Data l q :=
  ⟨(g.held (.inl hit)).1,g.separate q hit,(g.held (.inl hit)).2.2.2⟩

theorem Bounds.data (g : Bounds l code) (hit : Reply.Data l q) :
    footprint l code q ∧ ¬ (own l).Contains q :=
  ⟨.inr (.inr (.inr hit)),fun bad => (g.held (.inr bad)).2.2.2 hit⟩

theorem SaveFrame.same (h : SaveFrame l code m n) (g : Bounds l code) : Unchanged l m n :=
  fun q hit => h q (g.data hit).1 (g.data hit).2

theorem SaveFrame.keep (h : SaveFrame l code m n) (g : Bounds l code) :
    ∀ q, code q → n.read8 q = m.read8 q :=
  fun q hit => h q (g.text hit).1 (g.separate q hit)

theorem unchanged_scratch (same : Unchanged l m n) (v : l.Valid d) : SameBytes m n l.scratch :=
  ⟨v.scratch.1,fun q hit => same q (.inr (.inl hit))⟩

/-- RequestStart uses the whole region below the caller frame. Its saved
    registers occupy exactly the RequestEnd frame on all three platforms. -/
def sendLayout (l : Layout) : Layout :=
  {l with sp := LookupStart.top l - BitVec.ofNat 64 l.linkBytes}

theorem send_upper (l : Layout) : Reply.upper (sendLayout l) = outer l := by
  unfold Reply.upper outer LookupStart.own
  change (⟨LookupStart.top l - BitVec.ofNat 64 l.linkBytes + BitVec.ofNat 64 l.linkBytes,_⟩ : Region) = _
  rw [BitVec.sub_add_cancel]
  cases e : l.isa <;> simp [sendLayout,e]

theorem Bounds.aligned (g : Bounds l code) (v : l.Valid d) : (top l).toNat % 16 = 0 := by
  rw [g.top_nat]
  change ((LookupStart.top l).toNat + (LookupStart.own l).bytes) % 16 = 0
  rw [g.child.top_nat]
  have h := v.stackAlign
  simp only [LookupStart.own,LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize] at h ⊢
  cases e : l.isa <;> simp [e] at h ⊢ <;> omega

end Discv5.OnPong
