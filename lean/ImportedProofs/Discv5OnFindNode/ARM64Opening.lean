import ImportedProofs.Discv5OnFindNode.ARM64Handoff
import ImportedProofs.Discv5OnFindNode.ARM64Boot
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

theorem field_entry (o : Start l i d code initial)
    (guard : Guard initial (pushed initial 6))
    (host : FieldMapping (msg_fieldCall initial.pc (pushed initial 6)) i.query code) :
    Replay initial.pc (continuation initial) (pushed initial 6) (msg_fieldEvents initial.pc) (msg_fieldCall initial.pc (pushed initial 6)) ∧
    Discv5.Requirements.MsgField.ARM64.Entry (msg_fieldCall initial.pc (pushed initial 6)) (shape i.query) := by
  refine ⟨?_,(field_args o).enter o host⟩
  have cur : Cursor initial 7 (pushed initial 6) :=
    ⟨(setup_cursor initial).1,o.entry.running,o.loaded o.text guard⟩
  exact msg_field_call o.entry cur

theorem field_post {xs} (o : Start l i d code initial)
    (entry : Discv5.Requirements.MsgField.ARM64.Entry (msg_fieldCall initial.pc (pushed initial 6)) (shape i.query))
    (run : Discv5.Requirements.MsgField.ARM64.Completed (msg_fieldCall initial.pc (pushed initial 6)) t xs) :
    Pinned l code initial (sitePC initial.pc 10) t ∧
    t.readReg64 (.gpr 0) = field l i.query ∧ Unchanged l initial.mem t.mem := by
  obtain ⟨pin,setup⟩ := (field_handoff o).leaf (field_abi links.field entry run)
  exact ⟨pin,(field_args o).returned links.field entry run,(o.save.same o.envelope).trans setup.same⟩

end Discv5.OnFindNode.ARM64
