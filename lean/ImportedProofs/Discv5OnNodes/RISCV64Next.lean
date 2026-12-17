import ImportedProofs.Discv5OnNodes.RISCV64Cursor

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

variable {k : Nat} {u : Machine} {original : SendMessage.Input}

theorem ScanRegs.resume (row : ScanRegs l i k s)
    (back : Returned s t) :
    ScanRegs l i k t := by
  exact ⟨(back.saved 2 (by decide)).trans row.request,
    (back.saved 3 (by decide)).trans row.index,
    (back.saved 4 (by decide)).trans row.limit,
    (back.saved 5 (by decide)).trans row.origin,
    (back.saved 6 (by decide)).trans row.lookup,
    (back.saved 8 (by decide)).trans row.count⟩

variable {e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u image}
    {c : NodesRecord.RISCV64.Interface e} {history : NodesRecord.RISCV64.History (visitLayout l i j x)}

theorem Checked.next (out : Checked code d c history t)
    (loop : Loop l i d code (reader p s) (ramView p s))
    (h : Handoff p base l code initial s u (childPC base .nodes_record) (sitePC base 93))
    (row : ScanRegs l i k u) (child : OnNodes.Child i.query j x) :
    Pinned p base l code initial (sitePC base 93) t ∧ ScanRegs l i k t ∧
      Loop l i (withUsed d (nextUsed d.used (NodesRecord.RISCV64.expected e).action))
        code (reader p t) (ramView p t) ∧
      Appended l d.used (nextUsed d.used (NodesRecord.RISCV64.expected e).action) (ramView p s) (ramView p t) := by
  have data := loop.keep (record_views p u) h.setup.same
  have fit := loop.space.valid
  have before : Appended l d.used d.used (ramView p s) (ramView p u) :=
    (queue_at fit loop.core).same ⟨fit.actions.1,fun q hit => h.setup q (.inr (.inr (.inr hit)))⟩
  refine ⟨h.resume out.returned out.post.frame,row.resume out.returned,
    data.next (record_views p t) child out.post ?_,before.trans out.post.effects⟩
  have good : UsableLookup (NodesRecord.inputAt (visitLayout l i j x) (reader p u) e.request).lookup :=
    data.good
  have usable : UsableLookup (NodesRecord.RISCV64.expected e).lookup :=
    reference_usable good ENRDecode.decompressKey ENRDecode.verifySignature x
  exact usable_transport out.lookup usable

end Discv5.OnNodes.RISCV64
