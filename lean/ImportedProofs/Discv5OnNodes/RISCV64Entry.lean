import ImportedProofs.Discv5OnNodes.RISCV64Header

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

variable {parsed : Parsed (visitLayout l i j x)}

def record_list (v : (visitLayout l i j x).Valid)
    (header : NodesRecord.RISCV64.HeaderEntry (visitLayout l i j x) p s base)
    (fields : Fields parsed (ramView p s)) (host : NodesRecord.RISCV64.VisitHost (visitLayout l i j x) p s base image parsed)
    (desc : NodesRecord.Descriptor (visitLayout l i j x)) (eq : parsed.item = some desc) :
    NodesRecord.RISCV64.ListGrant desc p base s image := by
  have len := fields.length desc eq
  refine ⟨by rw [← view_word]; exact len,?_⟩
  intro small
  let service := host.load desc eq small
  have loc := fields.offset desc eq small
  exact ⟨⟨v,header,fields.wire desc eq small,by rw [← view_word]; exact len,
    by rw [← view_word]; exact loc,
    service.itemApart,service.stackApart,service.contiguous,service.write,service.copy,service.scratch,service.decoder,service.returnSite⟩,
    service.filter,service.writes⟩

theorem fixed_apart (g : Bounds l code) (space : Space l d (reserve l code))
    (linear : RequestDispatch.RISCV64.Linear p l (reserve l code))
    (v : (visitLayout l i j x).Valid)
    (h : NodesRecord.RISCV64.HeaderEntry (visitLayout l i j x) p s base)
    (a b : Address) (data : NodesRecord.FixedByte (visitLayout l i j x) a)
    (saved : (stack s).Contains b) : p.physical a ≠ p.physical b := by
  have region : stack s = (visitLayout l i j x).saved := by
    rw [stack,h.sp,NodesRecord.Layout.saved,h.target]
    rfl
  rw [region] at saved
  have within := (NodesRecord.Layout.stack_partition v).1.2 b saved
  have area : OnPong.footprint l code a := by
    apply Or.inr
    apply Or.inr
    apply Or.inr
    rcases data.data v with work | state | actions
    · exact .inr (.inl work)
    · exact .inl state
    · exact .inr (.inr actions)
  intro mapped
  have same := linear.unique a b area (visit_stack g space within) mapped
  exact (data.data v).stack v (same.symm ▸ within)

noncomputable def record_entry (g : Bounds l code) (space : Space l d (reserve l code))
    (linear : RequestDispatch.RISCV64.Linear p l (reserve l code))
    (arch : l.isa = .riscv64) (v : (visitLayout l i j x).Valid)
    (ready : AtChild l s) (pc : s.regs.get? .PC = some base) (args : RecordArgs l i j s)
    (core : Core (ramView p s) l d) (src : Sources l i (ramView p s))
    (fields : Fields parsed (ramView p s)) (host : NodesRecord.RISCV64.VisitHost (visitLayout l i j x) p s base image parsed) :
    NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image := by
  have header := record_header arch v ready pc args fields host.access
  exact ⟨v,header,fixed_apart g space linear v header,sought (reader p s) (ramView p s) l i,
    src.init (record_views p s) space.valid core j x,parsed.item,parsed.bytes,
    record_list v header fields host⟩

end Discv5.OnNodes.RISCV64
