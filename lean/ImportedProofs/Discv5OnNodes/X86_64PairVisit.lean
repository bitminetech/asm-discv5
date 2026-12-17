import ImportedProofs.Discv5OnNodes.Sender
import ImportedProofs.Discv5OnNodes.X86_64EndTrace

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

variable {image' : ENRDecode.X86_64.LinkLayout}

structure RecordData (e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image) (f : NodesRecord.X86_64.Entry (visitLayout l i j x) t image') : Prop where
  regs : s.regs = t.regs
  table : OnAddNode.X86_64.PublicTable ((reader s).table l.scratch.base) ((reader t).table l.scratch.base)
  rows : ∀ k, selected i = some k → NodesRecord.RowPublic (visitLayout l i j x) (reader s) (reader t)
  used : NodesRecord.usedAt (visitLayout l i j x) (reader s) = NodesRecord.usedAt (visitLayout l i j x) (reader t)
  authorities : ∀ d (ka : e.item = some d) (kb : f.item = some d) (small : d.wire.size ≤ 300),
    let a := ((e.list d ka).load small).e.decoder
    let b := ((f.list d kb).load small).e.decoder
    a.caller = b.caller ∧ a.point = b.point ∧ a.verify = b.verify

inductive Paired (l : Layout) (i : Input) : Event → Event → Prop where
  | common (e) (ordinary : ∀ xs q ys n, e ≠ .visit xs q ys n) : Paired l i e e
  | record {j : Nat} {x : Item} {u u' t t' : Cpu} {image : ENRDecode.X86_64.LinkLayout}
      {a : NodesRecord.X86_64.Entry (visitLayout l i j x) u image} {b : NodesRecord.X86_64.Entry (visitLayout l i j x) u' image}
      {ys ys' : NodesRecord.X86_64.History (visitLayout l i j x)} (xs : List Access)
      (left : NodesRecord.X86_64.Run a ys t) (right : NodesRecord.X86_64.Run b ys' t')
      (paired : RecordTrace a b ys ys') :
      Paired l i (.visit xs (visitLayout l i j x) ys (ys.wrapper u a.request).length)
        (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' b.request).length)

theorem pair_record (imageEq : image = image') (pc : u.rip = u'.rip)
    {e : NodesRecord.X86_64.Entry (visitLayout l i j x) u image} {f : NodesRecord.X86_64.Entry (visitLayout l i j x) u' image'}
    (ca : NodesRecord.X86_64.Interface e) (cb : NodesRecord.X86_64.Interface f)
    (source : e.request = sought (reader initial) (byteView initial.mem) l i ∧
      (byteView u.mem).read64 ((visitLayout l i j x).item.base+8#64) = (byteView initial.mem).read64 ((visitLayout l i j x).item.base+8#64))
    (target : f.request = sought (reader other) (byteView other.mem) l i ∧
      (byteView u'.mem).read64 ((visitLayout l i j x).item.base+8#64) = (byteView other.mem).read64 ((visitLayout l i j x).item.base+8#64))
    (req : sought (reader initial) (byteView initial.mem) l i = sought (reader other) (byteView other.mem) l i)
    (data : ∀ r, e.item = some r → r.wire.size ≤ 300 →
      (byteView initial.mem).read64 ((visitLayout l i j x).item.base+8#64) = (byteView other.mem).read64 ((visitLayout l i j x).item.base+8#64) ∧ RecordData e f)
    {ys ys' : NodesRecord.X86_64.History (visitLayout l i j x)} (xs : List Access)
    (left : NodesRecord.X86_64.Run e ys t) (right : NodesRecord.X86_64.Run f ys' t') :
    Paired l i (.visit xs (visitLayout l i j x) ys (ys.wrapper u e.request).length)
      (.visit xs (visitLayout l i j x) ys' (ys'.wrapper u' f.request).length) ∧
      NodesRecord.X86_64.disclosed e = NodesRecord.X86_64.disclosed f := by
  subst image'
  have result : RecordTrace e f ys ys' := by
    refine record_trace pc ca cb ?_ ?_ left right
    · intro r hit small
      exact source.2.trans (((data r hit small).1).trans target.2.symm)
    intro r hit small
    have shared := (data r hit small).2
    have same := source.1.trans (req.trans target.1.symm)
    exact ⟨shared.regs,(request_at e).symm.trans (same.trans (request_at f)),
      shared.table,shared.rows,shared.used,shared.authorities⟩
  exact ⟨.record xs left right result,result.visible⟩

end Discv5.OnNodes.X86_64
