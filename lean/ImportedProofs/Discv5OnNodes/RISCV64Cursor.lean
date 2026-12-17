import ImportedProofs.Discv5OnNodes.Loop
import ImportedProofs.Discv5OnNodes.RISCV64Checked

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

structure ScanRegs (l : Layout) (i : Input) (k : Nat) (s : Machine) : Prop where
  request : s.regs.get? .x9 = some (record l (indexOf i)).base
  index : s.regs.get? .x18 = some (num k)
  limit : s.regs.get? .x19 = some (num (stop i.query))
  origin : s.regs.get? .x20 = some (OnPong.origin l i.query)
  lookup : s.regs.get? .x21 = some (lookupAddr l i)
  count : s.regs.get? .x23 = some (reported i)

structure Visiting (l : Layout) (i : Input) (j k : Nat) (s : Machine) : Prop extends ScanRegs l i k s where
  item : s.regs.get? .x22 = some (OnPong.location l i.query j)

theorem visit_args (l : Layout) (i : Input) (j : Nat) (s : Machine) (base : Address) :
    RecordArgs l i j (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)) := by
  constructor
  all_goals
    unfold nodes_recordCall called
    iterate 3 rw [read_put_other _ _ _ _ (by decide)]
    iterate 15 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_here _ _ _ _ (by decide)
  · iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_here _ _ _ _ (by decide)
  · rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_here _ _ _ _ (by decide)
  · exact advance_here _ _ _ _ (by decide)

theorem visit_cursor (row : Visiting l i j k s)
    (_pin : Pinned p base l code initial (sitePC base 73) s) :
    ScanRegs l i k (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)) := by
  constructor
  all_goals
    unfold nodes_recordCall called
    iterate 3 rw [read_put_other _ _ _ _ (by decide)]
    iterate 15 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · exact row.request
  · exact row.index
  · exact row.limit
  · exact row.origin
  · exact row.lookup
  · exact row.count

end Discv5.OnNodes.RISCV64
