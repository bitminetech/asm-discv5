import ImportedProofs.Discv5OnPing.X86_64Writer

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

variable (o : Start l i r code initial) (back : Back l initial 15 s)
    (frame : CallFrame l code (byteView (frameState initial).mem) (byteView s.mem))
include o back frame

theorem prepare_id (mapping : ReqidOut.X86_64.TalkMapping (access auth) (identifierCall initial.rip s) code) :
    Replay initial.rip (continuation initial) s (identifierEvents initial.rip (stack initial).base) (identifierCall initial.rip s) ∧
    Args l r (identifierCall initial.rip s) ∧ ReqidOut.X86_64.Entry (access auth) (identifierCall initial.rip s) ∧
    CallFrame l code (byteView (frameState initial).mem) (byteView (identifierCall initial.rip s).mem) := by
  have same : CallFrame l code (byteView (frameState initial).mem) (byteView (identifierCall initial.rip s).mem) := by
    refine frame.trans (call_frame o.space o.arch s.mem (s.regs.rsp-8) (sitePC initial.rip 18) ?_)
    rw [back.sp]; exact o.sp
  have parsed := parsed_kept o.space o.save same o.parsed
  have args : Args l r (identifierCall initial.rip s) :=
    ⟨o.arch,(congrArg (fun z => z-8#64) back.sp).trans o.sp,back.work,parsed⟩
  have cur : Cursor initial 15 s := ⟨back.pc,back.live,
    o.loaded (s := s) (frame.image o.space o.save)⟩
  have path := identifier_call o.entry cur (o.child .identifier)
  rw [back.sp] at path
  exact ⟨path,args,finish_entry args o.space mapping back.live back.df,same⟩

end Discv5.OnPing.X86_64
