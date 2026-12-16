import ImportedProofs.Discv5OnPing.RISCV64Pub

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))}
theorem Front.shortProbe (f : Front p base l i r d code initial) :
    ∃ e t y, Probed p base initial e t y ∧ e.steps ≤ Discv5.Requirements.MsgField.RISCV64.bound + 89 := by
  obtain ⟨s,xs,field,short⟩ := (links.field.termination (view p (first p base initial l)) (first p base initial l) d.shape f.field_entry).1
  have next := f.next field
  obtain ⟨t,ys,item,small,_⟩ := links.uint.termination (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (childPC base .uint) next.2.2.2
  have check := f.test_run field item
  refine ⟨⟨(startTrace base initial),xs,(uintEvents base),ys,selectTrace base⟩,t,(tested base (Table.status (ramView p initial) l d) t),⟨(first p base initial l),s,(uintCall s base (d.field l) l.scratch.base),
    f.origin.run,rfl,field,next.1,rfl,item,check.1,rfl⟩,?_⟩
  change (startTrace base initial).length + xs.length + (uintEvents base).length + ys.length +
    (selectTrace base).length ≤ _
  rw [show (startTrace base initial).length = 17 from rfl,show (uintEvents base).length = 3 from rfl,
    show (selectTrace base).length = 1 from rfl]
  omega

def Budget (base : Address) (r : Request) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) (n : Nat) : Prop :=
  n ≤ Discv5.Requirements.MsgField.RISCV64.bound + 104 ∨
  ∃ m w ws, Ported p base l r initial m ∧
    MsgFinish.RISCV64.Completed (Reply.RISCV64.childPC (childPC base .reply) .finishMessage) (Reply.RISCV64.first p (childPC base .reply) (replyCall m base (atField l (response r).payload.length) l.scratch.base) l) w ws ∧
      n ≤ Discv5.Requirements.MsgField.RISCV64.bound + 633 + (35 + 9200 + SendMessage.RISCV64.instructionBound c (Reply.RISCV64.sendCall w (childPC base .reply) l.scratch.base))

end Discv5.OnPing.RISCV64
