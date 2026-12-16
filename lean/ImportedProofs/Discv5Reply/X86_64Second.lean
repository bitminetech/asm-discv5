import ImportedProofs.Discv5Reply.X86_64Back

namespace Discv5.Reply.X86_64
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

open PacketEncode.X86_64 (fixedRegs)

structure Parameters (l : Layout) (dest ret : Address) (s : Cpu) : Prop where
  pc : s.rip = dest
  link : continuation s = ret
  sp : s.regs.rsp = l.sp
  work : s.regs.rdi = l.scratch.base
  peer : s.regs.rsi = l.target.base
  ep : s.regs.rdx = l.endpoint.base
  live : s.ms = none
  df : s.flags.df = false

theorem second_fixed (base : Address) (t : Cpu) :
    fixedRegs (sendCall base t) = fixedRegs t := rfl

theorem parameters (o : Start l i r code initial) (h : Back l initial t) :
    Parameters l (childPC initial.rip .send) (sitePC initial.rip 13) (sendCall initial.rip t) := by
  have peer : l.target.base = l.scratch.base + 176 := by
    rw [Layout.target,o.space.reply]; rfl
  have ep : l.endpoint.base = l.scratch.base + 32 := by
    rw [Layout.endpoint,o.space.reply]; rfl
  exact ⟨rfl,Bucket.X86_64.read_write_word _ _ _,(congrArg (fun v => v-8#64) h.sp).trans o.sp,
    h.work,(congrArg (fun v => v + 176) h.work).trans peer.symm,
    (congrArg (fun v => v + 32) h.work).trans ep.symm,h.live,h.df⟩

theorem second_run (o : Start l i r code initial) (h : Back l initial t)
    (loaded : ImageLoaded initial.rip t.mem) :
    Replay initial.rip (continuation initial) t (sendEvents initial.rip (stack initial).base) (sendCall initial.rip t) := by
  have run := send_call o.entry ⟨h.pc,h.live,loaded⟩ (o.child .send)
  rw [h.sp] at run
  exact run

theorem Start.retains {xs} (o : Start l i r code initial) (entry : MsgFinish.X86_64.Entry auth (first initial))
    (run : MsgFinish.X86_64.Completed (first initial) t xs) : Retained l code i (byteView initial.mem) (byteView (frameState initial).mem) (byteView (sendCall initial.rip t).mem) := by
  have call := o.called_frame
  have input := payload_kept o.space o.save call o.fields
  have data := encoded o.args o.space input entry run
  have frame := finish_effect o.args o.space entry run
  refine retained o.space o.save call frame ?_ data
  have back := (o.after_finish entry run).1
  exact call_frame o.space o.arch t.mem (t.regs.rsp-8) (sitePC initial.rip 13)
    ((congrArg (fun w => w-8#64) back.sp).trans o.sp)

end Discv5.Reply.X86_64
