import ImportedProofs.Discv5OnTalkReq.X86_64Map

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

open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

theorem call_frame (g : Space l i id code) (arch : l.isa = .x86_64)
    (m : Mem) (addr value : Address) (eq : addr = level l) :
    CallFrame l code (byteView m) (byteView (m.writeSize .q addr value)) := by
  intro q _ free
  apply writeN_outside _ _ _ _ 8
  intro j hj hit
  apply free
  left
  rw [hit,eq]
  apply return_in g arch
  apply Bucket.X86_64.offset_in _ hj
  change (level l).toNat + 8 ≤ 2^64
  have hi := g.top
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,arch]; rfl
  rw [g.level_nat]
  omega

namespace Start
variable (o : Start l i id code initial)
include o

theorem called_frame : CallFrame l code (byteView (frameState initial).mem) (byteView (first initial).mem) :=
  call_frame o.space o.arch (frameState initial).mem ((frameState initial).regs.rsp-8)
    (sitePC initial.rip 9) ((congrArg (fun z => z-8#64) (setup_cursor initial).2.1).trans o.sp)

theorem args : Args l id (first initial) := by
  have parsed : Parsed (byteView (first initial).mem) l id :=
    parsed_kept o.space o.save o.called_frame o.parsed
  exact ⟨o.arch,(congrArg (fun z => z-8#64) (setup_cursor initial).2.1).trans o.sp,o.work,parsed⟩

theorem enter (m : ReqidOut.X86_64.TalkMapping (access auth) (first initial) code) :
    ReqidOut.X86_64.Entry (access auth) (first initial) := by
  exact finish_entry o.args o.space m o.entry.running o.direction

end Start
end Discv5.OnTalkReq.X86_64
