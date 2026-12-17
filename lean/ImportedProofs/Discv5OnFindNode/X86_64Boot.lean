import ImportedProofs.Discv5OnFindNode.X86_64Leaf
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

open Bucket.X86_64 (read_write_word)

theorem Handoff.leaf {u : Cpu} {target back : Address}
    (h : Handoff l code initial s u target back)
    (res : Returned u t ∧ t.mem = u.mem) :
    Pinned l code initial back t ∧ Setup l code (byteView s.mem) (byteView t.mem) := by
  have setup : Setup l code (byteView u.mem) (byteView t.mem) := by
    intro q _
    rw [res.2]
  exact ⟨h.resume res.1 (fun q hit => setup q (.inl hit)),h.setup.trans setup⟩

theorem field_handoff (o : Start l i d code initial) :
    Handoff l code initial (frameState initial) (msg_fieldCall initial.rip (frameState initial))
      (childPC initial.rip .msg_field) (sitePC initial.rip 10) := by
  have sp := (setup_cursor initial).2.1.trans o.sp
  have setup := pushed_link o sp (sitePC initial.rip 10)
  exact ⟨⟨congrArg (· - 8#64) sp,o.entry.running,o.direction⟩,rfl,read_write_word _ _ _,setup,o.work,
    rfl,fun q hit => setup q (.inl (hit.imp_right And.left))⟩

theorem field_args (o : Start l i d code initial) :
    FieldArgs l i.query (msg_fieldCall initial.rip (frameState initial)) := by
  have call := field_handoff o
  have data := o.before.keep (unchanged_preserved ((o.save.same o.envelope).trans call.setup.same))
  exact ⟨call.toAtChild,o.work,rfl,data.decoded⟩

end Discv5.OnFindNode.X86_64
