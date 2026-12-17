import ImportedProofs.Discv5OnNodes.RISCV64Trace
import ImportedProofs.Discv5OnNodes.RISCV64Evidence

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}


/-- Non-visit events include child observations. A visit charges its
    caller and record wrappers and the common scheduled child history.
    An oversized list is skipped before loading its payload offset. -/
structure Costs where
  event : Event → Nat
  visit : List Access → (area : NodesRecord.Layout) → List Access →
    Option (NodesRecord.RISCV64.History area) → Nat

inductive Priced (cost : Costs) (l : Layout) (i : Input) (p : Placement) (base : Address) : Event → Event → Nat → Nat → Prop where
  | common (e) (ordinary : ∀ xs q ys n, e ≠ .visit xs q ys n) : Priced cost l i p base e e (cost.event e) (cost.event e)
  | record {j : Nat} {x : Item} {u u' t t' : Machine} {image : ENRDecode.RISCV64.LinkedImage}
      {a : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u image} {b : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u' image}
      {ys ys' : NodesRecord.RISCV64.History (visitLayout l i j x)} (xs : List Access)
      (left : NodesRecord.RISCV64.Run a ys t) (right : NodesRecord.RISCV64.Run b ys' t')
      {h : NodesRecord.RISCV64.History (visitLayout l i j x)} {v w}
      (one : NodesRecord.RISCV64.Run a h v) (two : NodesRecord.RISCV64.Run b h w) :
      Priced cost l i p base (.visit xs (visitLayout l i j x) ys (ys.wrapper u (childPC base .nodes_record) a.request).length)
        (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' (childPC base .nodes_record) b.request).length)
        (cost.visit xs (visitLayout l i j x) (h.wrapper u (childPC base .nodes_record) a.request) (some h))
        (cost.visit xs (visitLayout l i j x) (h.wrapper u' (childPC base .nodes_record) b.request) (some h))
  | large {j : Nat} {x : Item} {u u' t t' : Machine} {image : ENRDecode.RISCV64.LinkedImage}
      {a : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u image} {b : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u' image}
      {ys ys' : NodesRecord.RISCV64.History (visitLayout l i j x)} (xs : List Access)
      (left : NodesRecord.RISCV64.Run a ys t) (right : NodesRecord.RISCV64.Run b ys' t')
      (oversize : ∃ d b, ys = .large d ∧ ys' = .large b ∧ d.length = b.length) :
      Priced cost l i p base (.visit xs (visitLayout l i j x) ys (ys.wrapper u (childPC base .nodes_record) a.request).length)
        (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' (childPC base .nodes_record) b.request).length)
        (cost.visit xs (visitLayout l i j x) (ys.wrapper u (childPC base .nodes_record) a.request) none)
        (cost.visit xs (visitLayout l i j x) (ys'.wrapper u' (childPC base .nodes_record) b.request) none)

private theorem equal_charge {cost : Costs} {e f : Event} {a b : Nat}
    (price : Priced cost l i p base e f a b) (same : a = b) :
    ∃ n, Priced cost l i p base e f n n := by
  subst b
  exact ⟨_,price⟩

theorem price_pair {e f : Event} (pair : Paired l i p base e f) (cost : Costs) :
    ∃ n, Priced cost l i p base e f n n := by
  cases pair with
  | common e ok => exact ⟨_,.common e ok⟩
  | record xs left right pair =>
    rcases pair.shared with ⟨h,v,w,one,two,eq⟩ | large
    · have priced := Priced.record (cost := cost) (l := l) (i := i) xs left right one two
      rw [← eq] at priced
      exact ⟨_,priced⟩
    · have priced := Priced.large (cost := cost) (l := l) (i := i) xs left right large
      exact equal_charge priced (by rw [pair.wrapper])

inductive Charges (cost : Costs) (l : Layout) (i : Input) (p : Placement) (base : Address) :
    List Event → List Event → Nat → Nat → Prop where
  | nil : Charges cost l i p base [] [] 0 0
  | cons {e f es fs a b m n} (head : Priced cost l i p base e f a b)
      (tail : Charges cost l i p base es fs m n) :
      Charges cost l i p base (e::es) (f::fs) (a+m) (b+n)

theorem charge_trace {es fs} (pairs : Aligned (Paired l i p base) es fs) (cost : Costs) :
    ∃ n, Charges cost l i p base es fs n n := by
  induction pairs with
  | nil => exact ⟨_,.nil⟩
  | cons head _ ih =>
    obtain ⟨_,h⟩ := price_pair head cost
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.cons h tail⟩

end Discv5.OnNodes.RISCV64
