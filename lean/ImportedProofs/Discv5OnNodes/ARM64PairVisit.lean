import ImportedProofs.Discv5OnNodes.Sender
import ImportedProofs.Discv5OnNodes.ARM64EndTrace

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

open Discv5.ENRDecode.ARM64.Architectural (registers)
variable {image' : NodesRecord.ARM64.Binding}

structure RecordData (e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image) (f : NodesRecord.ARM64.Entry (visitLayout l i j x) t image') : Prop where
  regs : registers s = registers t
  visible : ∀ q, (NodesRecord.ARM64.deployment (visitLayout l i j x) s image).immutable q →
    ¬(visitLayout l i j x).stack.Contains q ∧ s.mem.read8 q = t.mem.read8 q
  table : OnAddNode.ARM64.PublicTable ((reader s).table l.scratch.base) ((reader t).table l.scratch.base)
  rows : ∀ k, selected i = some k → NodesRecord.RowPublic (visitLayout l i j x) (reader s) (reader t)
  used : NodesRecord.usedAt (visitLayout l i j x) (reader s) = NodesRecord.usedAt (visitLayout l i j x) (reader t)

inductive Paired (l : Layout) (i : Input) : Event → Event → Prop where
  | common (e) (ordinary : ∀ xs q ys n, e ≠ .visit xs q ys n) : Paired l i e e
  | record {j : Nat} {x : Item} {u u' t t' : State} {image : NodesRecord.ARM64.Binding}
      {a : NodesRecord.ARM64.Entry (visitLayout l i j x) u image} {b : NodesRecord.ARM64.Entry (visitLayout l i j x) u' image}
      {ys ys' : NodesRecord.ARM64.History (visitLayout l i j x)} (xs : List Access)
      (left : NodesRecord.ARM64.Run a ys t) (right : NodesRecord.ARM64.Run b ys' t')
      (paired : RecordTrace a b ys ys') :
      Paired l i (.visit xs (visitLayout l i j x) ys (ys.wrapper u a.request).length)
        (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' b.request).length)

theorem pair_record (imageEq : image = image') (pc : u.pc = u'.pc)
    {e : NodesRecord.ARM64.Entry (visitLayout l i j x) u image} {f : NodesRecord.ARM64.Entry (visitLayout l i j x) u' image'}
    (ca : NodesRecord.ARM64.Interface e) (cb : NodesRecord.ARM64.Interface f)
    (source : e.request = sought (reader initial) initial.mem l i ∧
      u.mem.read64 ((visitLayout l i j x).item.base+8#64) = initial.mem.read64 ((visitLayout l i j x).item.base+8#64))
    (target : f.request = sought (reader other) other.mem l i ∧
      u'.mem.read64 ((visitLayout l i j x).item.base+8#64) = other.mem.read64 ((visitLayout l i j x).item.base+8#64))
    (req : sought (reader initial) initial.mem l i = sought (reader other) other.mem l i)
    (data : ∀ r, e.item = some r → r.wire.size ≤ 300 →
      initial.mem.read64 ((visitLayout l i j x).item.base+8#64) = other.mem.read64 ((visitLayout l i j x).item.base+8#64) ∧ RecordData e f)
    {ys ys' : NodesRecord.ARM64.History (visitLayout l i j x)} (xs : List Access)
    (left : NodesRecord.ARM64.Run e ys t) (right : NodesRecord.ARM64.Run f ys' t') :
    Paired l i (.visit xs (visitLayout l i j x) ys (ys.wrapper u e.request).length)
      (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' f.request).length) ∧
      NodesRecord.ARM64.disclosed e = NodesRecord.ARM64.disclosed f := by
  subst image'
  have result : RecordTrace e f ys ys' := by
    refine record_trace pc ca cb ?_ ?_ left right
    · intro r hit small
      exact source.2.trans (((data r hit small).1).trans target.2.symm)
    intro r hit small
    have shared := (data r hit small).2
    have same := source.1.trans (req.trans target.1.symm)
    exact ⟨shared.regs,shared.visible,(request_at e).symm.trans (same.trans (request_at f)),
      shared.table,shared.rows,shared.used⟩
  exact ⟨.record xs left right result,result.visible⟩

end Discv5.OnNodes.ARM64
