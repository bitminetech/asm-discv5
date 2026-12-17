import ImportedProofs.Discv5OnNodes.ARM64Cursor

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

variable {k : Nat} {u : State} {original : SendMessage.Input}

theorem ScanRegs.resume (row : ScanRegs l i k s)
    (back : Returned s t) :
    ScanRegs l i k t := by
  exact ⟨(back.saved 19 (by decide) (by decide)).trans row.request,
    (back.saved 20 (by decide) (by decide)).trans row.index,
    (back.saved 21 (by decide) (by decide)).trans row.limit,
    (back.saved 22 (by decide) (by decide)).trans row.origin,
    (back.saved 23 (by decide) (by decide)).trans row.lookup,
    (back.saved 25 (by decide) (by decide)).trans row.count⟩

variable {e : NodesRecord.ARM64.Entry (visitLayout l i j x) u image}
    {c : NodesRecord.ARM64.Interface e} {history : NodesRecord.ARM64.History (visitLayout l i j x)}

theorem Checked.next (out : Checked code d c history t)
    (loop : Loop l i d code (reader s) s.mem)
    (h : Handoff l code initial s u (childPC initial.pc .nodes_record) (sitePC initial.pc 88))
    (row : ScanRegs l i k u) (child : OnNodes.Child i.query j x) :
    Pinned l code initial (sitePC initial.pc 88) t ∧ ScanRegs l i k t ∧
      Loop l i (withUsed d (nextUsed d.used (NodesRecord.ARM64.expected e).action))
        code (reader t) t.mem ∧
      Appended l d.used (nextUsed d.used (NodesRecord.ARM64.expected e).action) s.mem t.mem := by
  have data := loop.keep (record_views u) h.setup.same
  have fit := loop.space.valid
  have before : Appended l d.used d.used s.mem u.mem :=
    (queue_at fit loop.core).same ⟨fit.actions.1,fun q hit => h.setup q (.inr (.inr (.inr hit)))⟩
  refine ⟨h.resume out.returned out.post.frame,row.resume out.returned,
    data.next (record_views t) child out.post ?_,before.trans out.post.effects⟩
  have good : UsableLookup (NodesRecord.inputAt (visitLayout l i j x) (reader u) e.request).lookup :=
    data.good
  have usable : UsableLookup (NodesRecord.ARM64.expected e).lookup :=
    reference_usable good ENRDecode.decompressKey ENRDecode.verifySignature x
  exact usable_transport out.lookup usable

end Discv5.OnNodes.ARM64
