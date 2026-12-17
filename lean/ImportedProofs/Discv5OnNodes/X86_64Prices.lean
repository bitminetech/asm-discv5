import ImportedProofs.Discv5OnNodes.X86_64Trace
import ImportedProofs.Discv5OnNodes.X86_64Evidence

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}


/-- Non-visit events include child observations. A visit charges its
    caller and record wrappers and the common scheduled child history.
    An oversized list is skipped before loading its payload offset. -/
structure Costs where
  event : Event → Nat
  visit : List Access → (area : NodesRecord.Layout) → List Access →
    Option (NodesRecord.X86_64.History area) → Nat

inductive Priced (cost : Costs) (l : Layout) (i : Input) : Event → Event → Nat → Nat → Prop where
  | common (e) (ordinary : ∀ xs q ys n, e ≠ .visit xs q ys n) : Priced cost l i e e (cost.event e) (cost.event e)
  | record {j : Nat} {x : Item} {u u' t t' : Cpu} {image : ENRDecode.X86_64.LinkLayout}
      {a : NodesRecord.X86_64.Entry (visitLayout l i j x) u image} {b : NodesRecord.X86_64.Entry (visitLayout l i j x) u' image}
      {ys ys' : NodesRecord.X86_64.History (visitLayout l i j x)} (xs : List Access)
      (left : NodesRecord.X86_64.Run a ys t) (right : NodesRecord.X86_64.Run b ys' t')
      {h : NodesRecord.X86_64.History (visitLayout l i j x)} {v w}
      (one : NodesRecord.X86_64.Run a h v) (two : NodesRecord.X86_64.Run b h w) :
      Priced cost l i (.visit xs (visitLayout l i j x) ys (ys.wrapper u a.request).length)
        (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' b.request).length)
        (cost.visit xs (visitLayout l i j x) (h.wrapper u a.request) (some h))
        (cost.visit xs (visitLayout l i j x) (h.wrapper u' b.request) (some h))
  | large {j : Nat} {x : Item} {u u' t t' : Cpu} {image : ENRDecode.X86_64.LinkLayout}
      {a : NodesRecord.X86_64.Entry (visitLayout l i j x) u image} {b : NodesRecord.X86_64.Entry (visitLayout l i j x) u' image}
      {ys ys' : NodesRecord.X86_64.History (visitLayout l i j x)} (xs : List Access)
      (left : NodesRecord.X86_64.Run a ys t) (right : NodesRecord.X86_64.Run b ys' t')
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

end Discv5.OnNodes.X86_64
