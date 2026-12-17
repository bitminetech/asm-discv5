import ImportedProofs.Discv5OnNodes.RISCV64Select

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

def InputRows (l : Layout) (i : Input) (p : Placement) (initial : Machine) :=
  Selected i → Sources l i (ramView p initial) ∧ UsableLookup (activeRow (reader p initial) l i)

theorem begin_scan (o : Start p base l i d code initial) (sel : Selected i)
    (rows : InputRows l i p initial) (clean : Unchanged l (ramView p initial) (ramView p s)) :
    Scanned l i d code (ramView p initial) (reader p s) (ramView p s) (OnNodes.start i.query) := by
  have data := o.before
  obtain ⟨src,good⟩ := rows sel
  have initialLoop : Loop l i d code (reader p initial) (ramView p initial) :=
    ⟨sel,sel.geometry o.envelope o.retire data,o.retire,data.data,data.routing,
      src,record_views p initial,good,data.clock⟩
  have loop := initialLoop.keep (record_views p s) clean
  have endAt := queue_at data.valid data.data
  exact ⟨d.used,loop,endAt.same ⟨data.valid.actions.1,fun q hit => clean q (.inr (.inr hit))⟩,
    Trail.begin data.valid sel data (record_views p s) clean⟩

end Discv5.OnNodes.RISCV64
