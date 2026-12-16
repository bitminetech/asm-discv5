import ImportedProofs.Discv5OnTalkReq.Keep
import ImportedProofs.Discv5OnTalkReq.X86_64Back

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

def second (base : Address) (t : Cpu) := replyCall base (appended base t)

theorem stored (base : Address) (out : t.regs.rax = OnTalkReq.destination l id) :
    Appended l code id (byteView t.mem) (byteView (appended base t).mem) := by
  change Appended l code id (byteView t.mem) (byteView (t.mem.writeSize .b t.regs.rax 128))
  rw [out]
  constructor
  · exact Mem.read_write_same _ _ _
  · intro q _ ne
    exact Mem.read_write_ne _ _ _ _ ne

theorem Start.retains {xs} (o : Start l i id code initial) (entry : ReqidOut.X86_64.Entry (access auth) (first initial))
    (run : ReqidOut.X86_64.Completed (first initial) t xs) :
    KeptBytes l i id code (byteView initial.mem) (byteView (frameState initial).mem) (byteView (second initial.rip t).mem) := by
  obtain ⟨out,bytes⟩ := finish_bytes o.args entry run
  have frame := finish_effect o.args o.space entry run
  refine retained o.space o.input o.save o.called_frame frame
    (stored initial.rip out) ?_ bytes
  have back := (o.after_finish entry run).1
  exact call_frame o.space o.arch (appended initial.rip t).mem (t.regs.rsp-8) (sitePC initial.rip 14)
    ((congrArg (fun w => w-8#64) back.sp).trans o.sp)

end Discv5.OnTalkReq.X86_64
