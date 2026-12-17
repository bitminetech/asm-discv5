import ImportedProofs.Discv5OnNodes.Bridge
import ImportedProofs.Discv5OnNodes.ARM64PairVisit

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

theorem Entry.at_record (g : Entry c)
    (prior : Context l i d code initial (.visit j x) s)
    (call : Handoff l code initial s u (childPC initial.pc .nodes_record) (sitePC initial.pc 72))
    (e : NodesRecord.ARM64.Entry (visitLayout l i j x) u c.image) :
    RecordAgreement (NodesRecord.inputAt (visitLayout l i j x) (reader u) e.request)
      (accumulated (seed l i (reader initial) initial.mem) i.query j) := by
  obtain ⟨hit,amount,loop,_,source⟩ := prior
  have kept := source.keep loop (record_views u) call.setup.same
  have now := loop.keep (record_views u) call.setup.same
  exact kept.compare now hit (record_views initial) (g.rows loop.selected).1 (request_at e)

open Crypto.ARM64.Imported (CPUProjection)
variable {image' : NodesRecord.ARM64.Binding}

structure DecoderContext (e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image) (f : NodesRecord.ARM64.Entry (visitLayout l i j x) t image') : Prop where
  regs : CPUProjection s = CPUProjection t
  visible : ∀ q, (NodesRecord.ARM64.deployment (visitLayout l i j x) s image).immutable q →
    ¬(visitLayout l i j x).stack.Contains q ∧ s.mem.read8 q = t.mem.read8 q
  table : OnAddNode.ARM64.PublicTable ((reader s).table l.scratch.base) ((reader t).table l.scratch.base)

theorem DecoderContext.complete
    {e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image}
    {f : NodesRecord.ARM64.Entry (visitLayout l i j x) t image'}
    (ctx : DecoderContext e f)
    (h : RecordAgreement (NodesRecord.inputAt (visitLayout l i j x) (reader s) e.request)
      (NodesRecord.inputAt (visitLayout l i j x) (reader t) f.request)) :
    RecordData e f :=
  ⟨ctx.regs,ctx.visible,ctx.table,h.row,h.used⟩

end Discv5.OnNodes.ARM64
