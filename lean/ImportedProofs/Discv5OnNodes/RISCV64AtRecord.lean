import ImportedProofs.Discv5OnNodes.Bridge
import ImportedProofs.Discv5OnNodes.RISCV64PairVisit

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

theorem Entry.at_record (g : Entry c)
    (prior : Context l i d code p initial (.visit j x) s)
    (call : Handoff p base l code initial s u (childPC base .nodes_record) (sitePC base 93))
    (e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u c.image) :
    RecordAgreement (NodesRecord.inputAt (visitLayout l i j x) (reader p u) e.request)
      (accumulated (seed l i (reader p initial) (ramView p initial)) i.query j) := by
  obtain ⟨hit,amount,loop,_,source⟩ := prior
  have kept := source.keep loop (record_views p u) call.setup.same
  have now := loop.keep (record_views p u) call.setup.same
  exact kept.compare now hit (record_views p initial) (g.rows loop.selected).1 (request_at e)

variable {image' : ENRDecode.RISCV64.LinkedImage}

structure DecoderContext (e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image) (f : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base t image') : Prop where
  regs : ∀ i, Crypto.RISCV64.SailPort.readGpr s i = Crypto.RISCV64.SailPort.readGpr t i

theorem DecoderContext.complete
    {e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image}
    {f : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base t image'}
    (ctx : DecoderContext e f) (table : OnAddNode.RISCV64.PublicTable ((reader p s).table l.scratch.base) ((reader p t).table l.scratch.base))
    (h : RecordAgreement (NodesRecord.inputAt (visitLayout l i j x) (reader p s) e.request)
      (NodesRecord.inputAt (visitLayout l i j x) (reader p t) f.request)) :
    RecordData e f :=
  ⟨ctx.regs,table,h.row,h.used⟩

end Discv5.OnNodes.RISCV64
