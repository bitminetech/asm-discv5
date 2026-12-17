import ImportedProofs.Discv5OnFindNode.X86_64Handoff
import ImportedProofs.Discv5OnFindNode.X86_64Boot
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {auth : MsgFinish.X86_64.Authority}

theorem field_entry (o : Start l i d code initial)
    (_guard : Guard initial (frameState initial))
    (host : FieldMapping auth (msg_fieldCall initial.rip (frameState initial)) i.query code) :
    Replay initial.rip (continuation initial) (frameState initial) (msg_fieldEvents initial.rip (frameState initial).regs.rsp) (msg_fieldCall initial.rip (frameState initial)) ∧
    Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) (msg_fieldCall initial.rip (frameState initial)) (shape i.query) := by
  refine ⟨?_,(field_args o).enter o host⟩
  have cur : Cursor initial 7 (frameState initial) :=
    ⟨(setup_cursor initial).1,o.entry.running,o.loaded o.text⟩
  exact msg_field_call o.entry cur (o.child _)

theorem field_post {xs} (o : Start l i d code initial)
    (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) (msg_fieldCall initial.rip (frameState initial)) (shape i.query))
    (run : Discv5.Requirements.MsgField.X86_64.Completed (msg_fieldCall initial.rip (frameState initial)) t xs) :
    Pinned l code initial (sitePC initial.rip 10) t ∧
    t.regs.rax = field l i.query ∧ Unchanged l (byteView initial.mem) (byteView t.mem) := by
  obtain ⟨pin,setup⟩ := (field_handoff o).leaf (field_abi links.field entry run)
  exact ⟨pin,(field_args o).returned links.field entry run,(o.save.same o.envelope).trans setup.same⟩

end Discv5.OnFindNode.X86_64
