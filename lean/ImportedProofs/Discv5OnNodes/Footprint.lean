import ImportedProofs.Discv5OnNodes.ActionView

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnPong (Bounds borrow reserve footprint)
open Crypto.Baseline (Address)
open Arm64 (Memory)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}
  {x : Item} {j : Nat} {code : Address → Prop} {q : Address}

theorem visit_stack (g : Bounds l code) (v : Space l d (reserve l code))
    (hit : (visitLayout l i j x).stack.Contains q) : footprint l code q :=
  (stack_placed g v.valid hit).elim (fun h => h.area g v) (fun h => .inr (.inr (.inl h)))

theorem borrow_away (g : Bounds l code) (v : Space l d (reserve l code))
    (geom : (visitLayout l i j x).Valid) (keep : borrow l code q) :
    NodesRecord.Outside (visitLayout l i j x) q ∧ ¬(visitLayout l i j x).stack.Contains q := by
  have free := g.apart q keep
  have apart : ¬ (visitLayout l i j x).stack.Contains q :=
    fun hit => visit_apart g v hit (.inl keep)
  obtain ⟨_,link,child,_⟩ := NodesRecord.Layout.stack_partition geom
  exact ⟨⟨fun h => free (.inr (.inl h.1)),fun h => free (.inl h.1),
    fun h => free (.inr (.inr h)),fun h => apart (child.2 q h),fun h => apart (link.2 q h)⟩,apart⟩

def KeptFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, borrow l code q → n.read8 q = m.read8 q

structure VisitPost (l : Layout) (i : Input) (d : SendMessage.Input) (code : Address → Prop)
    (j : Nat) (x : Item) (action : Option EmitFound.Record) (m n : Memory) : Prop where
  same : Stable (visitLayout l i j x) m n
  frame : KeptFrame l code m n
  effects : Appended l d.used (nextUsed d.used action) m n
  limit : BoundedRow l i n

variable {action : Option EmitFound.Record}
theorem VisitPost.follows (post : VisitPost l i d code j x action m n)
    (valid : l.Valid d) (data : Core m l d) (geom : ShapeFits l i)
    (src : Sources l i m) (child : Child i.query j x) :
    let update := withUsed d (nextUsed d.used action)
    l.Valid update ∧ Core n l update ∧ Sources l i n :=
  ⟨post.effects.endAt.valid valid,
    post.same.core valid (geom _ _ child) data post.effects.endAt,
    src.stable geom child post.same post.limit⟩

end Discv5.OnNodes
