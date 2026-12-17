import ImportedProofs.Discv5OnFindNode.RISCV64Handoff
import ImportedProofs.Discv5OnFindNode.RISCV64Boot
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

theorem field_entry (o : Start p base l i d code initial)
    (guard : Guard p base initial (pushState p initial base 13))
    (host : FieldMapping p (msg_fieldCall (pushState p initial base 13) base l.scratch.base) i.query code) :
    BodyReplay base (link initial) (pushState p initial base 13) (msg_fieldEvents base) (msg_fieldCall (pushState p initial base 13) base l.scratch.base) ∧
    Discv5.Requirements.MsgField.RISCV64.Entry (view p (msg_fieldCall (pushState p initial base 13) base l.scratch.base)) (msg_fieldCall (pushState p initial base 13) base l.scratch.base) (shape i.query) := by
  refine ⟨?_,(field_args o).enter o host⟩
  have cursor := setup_cursor p initial base
  exact (msg_field_call guard cursor.1 (cursor.2.2.2.1.trans o.work) (o.aligned _)).1

theorem field_post {xs} (o : Start p base l i d code initial)
    (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p (msg_fieldCall (pushState p initial base 13) base l.scratch.base)) (msg_fieldCall (pushState p initial base 13) base l.scratch.base) (shape i.query))
    (run : Discv5.Requirements.MsgField.RISCV64.Completed (msg_fieldCall (pushState p initial base 13) base l.scratch.base) t xs) :
    Pinned p base l code initial (sitePC base 17) t ∧
    t.regs.get? .x10 = some (field l i.query) ∧ Unchanged l (ramView p initial) (ramView p t) := by
  obtain ⟨pin,setup⟩ := (field_handoff o).leaf (field_abi links.field entry run)
  exact ⟨pin,(field_args o).returned links.field entry run,(o.save.same o.envelope).trans setup.same⟩

end Discv5.OnFindNode.RISCV64
