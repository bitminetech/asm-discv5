import ImportedProofs.Discv5Timers.X86_64Handoff

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



open Bucket.X86_64 (read_write_word)

structure PingArgs (l : Layout) (j : Nat) (u : Cpu) : Prop where
  first : u.regs.rdi = l.scratch.base
  second : u.regs.rsi = node l j
  third : u.regs.rdx = 513
  fourth : u.regs.rcx = 0
  fifth : u.regs.r8 = 0

theorem ping_handoff (j : Nat) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.ping j) s) (args : Args l i allocated s (.ping j)) :
    let u := request_startCall initial.rip s
    Replay initial.rip (continuation initial) s (localTrace initial l.scratch.base l.state i (.ping j)) u ∧
    Handoff l code initial s u (childPC initial.rip .request_start) (sitePC initial.rip (position (.allocation j))) ∧
    PingArgs l j u := by
  have path := request_start_call o.entry h.pc (o.child _)
  rw [h.sp,← o.sp] at path
  have setup := pushed_link o h.sp (sitePC initial.rip (position (.allocation j)))
  refine ⟨path,⟨⟨congrArg (· - 8#64) h.sp,h.pc.live,df o h.fixed⟩,rfl,
    read_write_word _ _ _,setup,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.fixed⟩,?_⟩
  exact ⟨h.work,args,rfl,rfl,rfl⟩

end Discv5.Timers.X86_64
