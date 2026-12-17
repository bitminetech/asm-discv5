import ImportedProofs.Discv5OnNodes.X86_64Cursor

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

variable {k : Nat} {u : Cpu} {original : SendMessage.Input}

theorem ScanRegs.resume (o : Start l i original code initial) (row : ScanRegs l i k s)
    (back : Returned s t) (keep : KeptFrame l code (byteView s.mem) (byteView t.mem)) :
    ScanRegs l i k t := by
  have same : SameBytes (byteView s.mem) (byteView t.mem) (own l) :=
    ⟨o.envelope.valid,fun q h => keep q (.inr h)⟩
  exact ⟨back.saved.1.trans row.request,
    back.saved.2.1.trans row.index,
    back.saved.2.2.1.trans row.limit,
    back.saved.2.2.2.1.trans row.origin,
    back.saved.2.2.2.2.1.trans row.lookup,
    (same.first (by rw [o.parent];change 8 ≤ 80;decide)).trans row.count⟩

variable {e : NodesRecord.X86_64.Entry (visitLayout l i j x) u image}
    {c : NodesRecord.X86_64.Interface e} {history : NodesRecord.X86_64.History (visitLayout l i j x)}

theorem Checked.next (out : Checked code d c history t)
    (o : Start l i original code initial)
    (loop : Loop l i d code (reader s) (byteView s.mem))
    (h : Handoff l code initial s u (childPC initial.rip .nodes_record) (sitePC initial.rip 70))
    (row : ScanRegs l i k u) (child : OnNodes.Child i.query j x) :
    Pinned l code initial (sitePC initial.rip 70) t ∧ ScanRegs l i k t ∧
      Loop l i (withUsed d (nextUsed d.used (NodesRecord.X86_64.expected e).action))
        code (reader t) (byteView t.mem) ∧
      Appended l d.used (nextUsed d.used (NodesRecord.X86_64.expected e).action) (byteView s.mem) (byteView t.mem) := by
  have data := loop.keep (record_views u) h.setup.same
  have fit := loop.space.valid
  have before : Appended l d.used d.used (byteView s.mem) (byteView u.mem) :=
    (queue_at fit loop.core).same ⟨fit.actions.1,fun q hit => h.setup q (.inr (.inr (.inr hit)))⟩
  refine ⟨h.resume out.returned out.post.frame,row.resume o out.returned out.post.frame,
    data.next (record_views t) child out.post ?_,before.trans out.post.effects⟩
  have good : UsableLookup (NodesRecord.inputAt (visitLayout l i j x) (reader u) e.request).lookup :=
    data.good
  have usable : UsableLookup (NodesRecord.X86_64.expected e).lookup :=
    reference_usable good ENRDecode.decompressKey ENRDecode.verifySignature x
  exact usable_transport out.lookup usable

end Discv5.OnNodes.X86_64
