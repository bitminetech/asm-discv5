import ImportedProofs.Discv5OnFindNode.ARM64Leaf
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

theorem Handoff.leaf {u : State} {target back : Address}
    (h : Handoff l code initial s u target back)
    (res : Returned u t ∧ t.mem = u.mem) :
    Pinned l code initial back t ∧ Setup l code s.mem t.mem := by
  have setup : Setup l code u.mem t.mem := by
    intro q _
    rw [res.2]
  exact ⟨h.resume res.1 (fun q hit => setup q (.inl hit)),h.setup.trans setup⟩

theorem field_handoff (o : Start l i d code initial) :
    Handoff l code initial (pushed initial 6) (msg_fieldCall initial.pc (pushed initial 6))
      (childPC initial.pc .msg_field) (sitePC initial.pc 10) := by
  have sp := (setup_cursor initial).2.1.trans o.sp
  exact ⟨⟨sp,o.entry.running⟩,rfl,rfl,fun _ _ => rfl,o.work,rfl,fun _ _ => rfl⟩

theorem field_args (o : Start l i d code initial) :
    FieldArgs l i.query (msg_fieldCall initial.pc (pushed initial 6)) := by
  have call := field_handoff o
  have data := o.before.keep (unchanged_preserved ((o.save.same o.envelope).trans call.setup.same))
  exact ⟨call.toAtChild,o.work,rfl,data.decoded⟩

end Discv5.OnFindNode.ARM64
