import ImportedProofs.Discv5OnFindNode.InputAt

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

open NodesPack (outer Unchanged)

def top (l : Layout) : Address := (outer l).base + BitVec.ofNat 64 (outer l).bytes

def own (l : Layout) : Region := ⟨top l,
  match l.isa with | .arm64 => 96 | .x86_64 => 80 | .riscv64 => 112⟩

def borrow (l : Layout) (code : Address → Prop) (q : Address) := code q ∨ (own l).Contains q

abbrev reserve (l : Layout) (code : Address → Prop) :=
  NodesSend.loan l (NodesPack.loan l (borrow l code))

def footprint (l : Layout) (code : Address → Prop) := Reply.footprint l (reserve l code)

def SaveFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ (own l).Contains q → n.read8 q = m.read8 q

structure Bounds (l : Layout) (code : Address → Prop) : Prop where
  child : NodesPack.Space l (borrow l code)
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
    footprint l code q ∧ ¬ (outer l).Contains q ∧ ¬ NodesPack.nested l q ∧ ¬ Reply.Data l q := by
  obtain ⟨a,b,c⟩ := g.child.held (.inl hit)
  exact ⟨a,g.child.outside q hit,b,c⟩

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

theorem protected_store (g : Bounds l code) (v : l.Valid d) {x : Word}
    (sub : Within ⟨q,8⟩ (temporary l)) (put : Write q x m n) :
    ∀ p, borrow l code p → n.read8 p = m.read8 p :=
  fun p hit => put.2 p (fun inside => (g.held hit).2.2.2
    (.inr (.inl ((temporary_in v).2 p (sub.2 p inside)))))

end Discv5.OnFindNode
