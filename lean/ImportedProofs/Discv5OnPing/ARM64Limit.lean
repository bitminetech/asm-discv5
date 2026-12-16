import ImportedProofs.Discv5OnPing.ARM64Pub

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))}
theorem Front.shortProbe (f : Front l i r d code initial) :
    ∃ e t y, Probed initial e t y ∧ e.steps ≤ Discv5.Requirements.MsgField.ARM64.bound + 65 := by
  obtain ⟨s,xs,field,_,short⟩ := (links.field.termination (first initial) d.shape f.field_entry).1
  have next := f.next field
  obtain ⟨t,ys,item,small,_⟩ := links.uint.termination (uintCall initial.pc s) next.2.2.2
  have check := f.test_run field item
  refine ⟨⟨(startTrace initial),xs,(uintEvents initial.pc),ys,selectTrace initial.pc⟩,t,(tested initial.pc (Table.status initial.mem l d) t),⟨(first initial),s,(uintCall initial.pc s),
    f.origin.run,rfl,field,next.1,rfl,item,check.1,rfl⟩,?_⟩
  change (startTrace initial).length + xs.length + (uintEvents initial.pc).length + ys.length +
    (selectTrace initial.pc).length ≤ _
  rw [show (startTrace initial).length = 10 from rfl,show (uintEvents initial.pc).length = 3 from rfl,
    show (selectTrace initial.pc).length = 1 from rfl]
  omega

def Budget (r : Request) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) (n : Nat) : Prop :=
  n ≤ Discv5.Requirements.MsgField.ARM64.bound + 72 ∨
  ∃ m w ws, Ported l r initial m ∧
    MsgFinish.ARM64.Completed (Reply.ARM64.first (replyCall initial.pc m)) w ws ∧
      n ≤ Discv5.Requirements.MsgField.ARM64.bound + 423 + (20 + 6500 + SendMessage.ARM64.instructionBound c (Reply.ARM64.sendCall (replyCall initial.pc m).pc w))

end Discv5.OnPing.ARM64
