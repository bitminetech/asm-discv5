import ImportedProofs.Discv5OnNodes.ARM64Trace
import ImportedProofs.Discv5OnNodes.ARM64Evidence

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}


/-- Non-visit events include child observations. A visit charges its
    caller and record wrappers and the common scheduled child history.
    An oversized list is skipped before loading its payload offset. -/
structure Costs where
  event : Event → Nat
  visit : List Access → (area : NodesRecord.Layout) → List Access →
    Option (NodesRecord.ARM64.History area) → Nat

inductive Priced (cost : Costs) (l : Layout) (i : Input) : Event → Event → Nat → Nat → Prop where
  | common (e) (ordinary : ∀ xs q ys n, e ≠ .visit xs q ys n) : Priced cost l i e e (cost.event e) (cost.event e)
  | record {j : Nat} {x : Item} {u u' t t' : State} {image : NodesRecord.ARM64.Binding}
      {a : NodesRecord.ARM64.Entry (visitLayout l i j x) u image} {b : NodesRecord.ARM64.Entry (visitLayout l i j x) u' image}
      {ys ys' : NodesRecord.ARM64.History (visitLayout l i j x)} (xs : List Access)
      (left : NodesRecord.ARM64.Run a ys t) (right : NodesRecord.ARM64.Run b ys' t')
      {h : NodesRecord.ARM64.History (visitLayout l i j x)} {v w}
      (one : NodesRecord.ARM64.Run a h v) (two : NodesRecord.ARM64.Run b h w) :
      Priced cost l i (.visit xs (visitLayout l i j x) ys (ys.wrapper u a.request).length)
        (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' b.request).length)
        (cost.visit xs (visitLayout l i j x) (h.wrapper u a.request) (some h))
        (cost.visit xs (visitLayout l i j x) (h.wrapper u' b.request) (some h))
  | large {j : Nat} {x : Item} {u u' t t' : State} {image : NodesRecord.ARM64.Binding}
      {a : NodesRecord.ARM64.Entry (visitLayout l i j x) u image} {b : NodesRecord.ARM64.Entry (visitLayout l i j x) u' image}
      {ys ys' : NodesRecord.ARM64.History (visitLayout l i j x)} (xs : List Access)
      (left : NodesRecord.ARM64.Run a ys t) (right : NodesRecord.ARM64.Run b ys' t')
      (oversize : ∃ d b, ys = .large d ∧ ys' = .large b ∧ d.length = b.length) :
      Priced cost l i (.visit xs (visitLayout l i j x) ys (ys.wrapper u a.request).length)
        (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' b.request).length)
        (cost.visit xs (visitLayout l i j x) (ys.wrapper u a.request) none)
        (cost.visit xs (visitLayout l i j x) (ys'.wrapper u' b.request) none)

private theorem equal_charge {cost : Costs} {e f : Event} {a b : Nat}
    (price : Priced cost l i e f a b) (same : a = b) :
    ∃ n, Priced cost l i e f n n := by
  subst b
  exact ⟨_,price⟩

theorem price_pair {e f : Event} (pair : Paired l i e f) (cost : Costs) :
    ∃ n, Priced cost l i e f n n := by
  cases pair with
  | common e ok => exact ⟨_,.common e ok⟩
  | record xs left right pair =>
    rcases pair.shared with ⟨h,v,w,one,two,eq⟩ | large
    · have priced := Priced.record (cost := cost) (l := l) (i := i) xs left right one two
      rw [← eq] at priced
      exact ⟨_,priced⟩
    · have priced := Priced.large (cost := cost) (l := l) (i := i) xs left right large
      exact equal_charge priced (by rw [pair.wrapper])

inductive Charges (cost : Costs) (l : Layout) (i : Input) :
    List Event → List Event → Nat → Nat → Prop where
  | nil : Charges cost l i [] [] 0 0
  | cons {e f es fs a b m n} (head : Priced cost l i e f a b)
      (tail : Charges cost l i es fs m n) :
      Charges cost l i (e::es) (f::fs) (a+m) (b+n)

theorem charge_trace {es fs} (pairs : Aligned (Paired l i) es fs) (cost : Costs) :
    ∃ n, Charges cost l i es fs n n := by
  induction pairs with
  | nil => exact ⟨_,.nil⟩
  | cons head _ ih =>
    obtain ⟨_,h⟩ := price_pair head cost
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.cons h tail⟩

end Discv5.OnNodes.ARM64
