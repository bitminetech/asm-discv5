import ImportedProofs.Discv5OnPing.X86_64Back

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open Discv5.PacketEncode.X86_64 (fixedRegs)
variable {d : Table}

theorem memory_frame (eq : t.mem = s.mem) : CallFrame l code (byteView s.mem) (byteView t.mem) := by
  intro q _ _
  rw [eq]

namespace Start
variable (o : Start l i r code initial)
include o

theorem uint_frame (h : Back l initial 10 t) (eq : t.mem = (first initial).mem) :
    CallFrame l code (byteView (frameState initial).mem) (byteView (uintCall initial.rip t).mem) := by
  have same : CallFrame l code (byteView (frameState initial).mem) (byteView t.mem) :=
    CallFrame.trans o.called_frame (memory_frame eq)
  refine same.trans (call_frame o.space o.arch t.mem (t.regs.rsp-8) (sitePC initial.rip 13) ?_)
  rw [h.sp]; exact o.sp

theorem uint_args (data : Table.Incoming (byteView initial.mem) l d)
    (h : Back l initial 10 t) (eq : t.mem = (first initial).mem) (arg : t.regs.rax = d.field l) :
    ItemArgs l d (uintCall initial.rip t) := by
  have incoming := data.keep o.space.inner.valid (scratch_kept o.space o.save (o.uint_frame h eq))
  exact ⟨⟨o.arch,(congrArg (fun z => z-8#64) h.sp).trans o.sp,h.live,h.df⟩,h.work,arg,incoming⟩

end Start
end Discv5.OnPing.X86_64
