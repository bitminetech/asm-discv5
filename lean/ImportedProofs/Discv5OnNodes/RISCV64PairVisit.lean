import ImportedProofs.Discv5OnNodes.Sender
import ImportedProofs.Discv5OnNodes.RISCV64EndTrace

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

variable {image' : ENRDecode.RISCV64.LinkedImage}

structure RecordData (e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image) (f : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base t image') : Prop where
  regs : ∀ i, Crypto.RISCV64.SailPort.readGpr s i = Crypto.RISCV64.SailPort.readGpr t i
  table : OnAddNode.RISCV64.PublicTable ((reader p s).table l.scratch.base) ((reader p t).table l.scratch.base)
  rows : ∀ k, selected i = some k → NodesRecord.RowPublic (visitLayout l i j x) (reader p s) (reader p t)
  used : NodesRecord.usedAt (visitLayout l i j x) (reader p s) = NodesRecord.usedAt (visitLayout l i j x) (reader p t)

inductive Paired (l : Layout) (i : Input) (p : Placement) (base : Address) : Event → Event → Prop where
  | common (e) (ordinary : ∀ xs q ys n, e ≠ .visit xs q ys n) : Paired l i p base e e
  | record {j : Nat} {x : Item} {u u' t t' : Machine} {image : ENRDecode.RISCV64.LinkedImage}
      {a : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u image} {b : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u' image}
      {ys ys' : NodesRecord.RISCV64.History (visitLayout l i j x)} (xs : List Access)
      (left : NodesRecord.RISCV64.Run a ys t) (right : NodesRecord.RISCV64.Run b ys' t')
      (paired : RecordTrace a b ys ys') :
      Paired l i p base (.visit xs (visitLayout l i j x) ys (ys.wrapper u (childPC base .nodes_record) a.request).length)
        (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' (childPC base .nodes_record) b.request).length)

theorem pair_record (imageEq : image = image')
    {e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u image} {f : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u' image'}
    (ca : NodesRecord.RISCV64.Interface e) (cb : NodesRecord.RISCV64.Interface f)
    (source : e.request = sought (reader p initial) (ramView p initial) l i ∧
      (ramView p u).read64 ((visitLayout l i j x).item.base+8#64) = (ramView p initial).read64 ((visitLayout l i j x).item.base+8#64))
    (target : f.request = sought (reader p other) (ramView p other) l i ∧
      (ramView p u').read64 ((visitLayout l i j x).item.base+8#64) = (ramView p other).read64 ((visitLayout l i j x).item.base+8#64))
    (req : sought (reader p initial) (ramView p initial) l i = sought (reader p other) (ramView p other) l i)
    (data : ∀ r, e.item = some r → r.wire.size ≤ 300 →
      (ramView p initial).read64 ((visitLayout l i j x).item.base+8#64) = (ramView p other).read64 ((visitLayout l i j x).item.base+8#64) ∧ RecordData e f)
    {ys ys' : NodesRecord.RISCV64.History (visitLayout l i j x)} (xs : List Access)
    (left : NodesRecord.RISCV64.Run e ys t) (right : NodesRecord.RISCV64.Run f ys' t') :
    Paired l i p base (.visit xs (visitLayout l i j x) ys (ys.wrapper u (childPC base .nodes_record) e.request).length)
      (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' (childPC base .nodes_record) f.request).length) ∧
      NodesRecord.RISCV64.disclosed e = NodesRecord.RISCV64.disclosed f := by
  subst image'
  have result : RecordTrace e f ys ys' := by
    refine record_trace ca cb ?_ ?_ left right
    · intro r hit small
      exact source.2.trans (((data r hit small).1).trans target.2.symm)
    intro r hit small
    have shared := (data r hit small).2
    have same := source.1.trans (req.trans target.1.symm)
    exact ⟨shared.regs,(request_at e).symm.trans (same.trans (request_at f)),
      shared.table,shared.rows,shared.used⟩
  exact ⟨.record xs left right result,result.visible⟩

end Discv5.OnNodes.RISCV64
