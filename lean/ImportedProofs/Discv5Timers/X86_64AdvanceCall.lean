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

structure AdvanceArgs (l : Layout) (k : Fin 4) (u : Cpu) : Prop where
  first : u.regs.rdi = l.scratch.base
  second : u.regs.rsi = lookup l k.val

theorem advance_handoff (k : Fin 4) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.advance k.val) s) (args : Args l i allocated s (.advance k.val)) :
    let u := lookup_advanceCall initial.rip s
    Replay initial.rip (continuation initial) s (localTrace initial l.scratch.base l.state i (.advance k.val)) u ∧
    Handoff l code initial s u (childPC initial.rip .lookup_advance) (sitePC initial.rip (position (.nextLookup k.val))) ∧
    AdvanceArgs l k u := by
  have path := lookup_advance_call o.entry h.pc (o.child _)
  rw [h.sp,← o.sp] at path
  have setup := pushed_link o h.sp (sitePC initial.rip (position (.nextLookup k.val)))
  refine ⟨path,⟨⟨congrArg (· - 8#64) h.sp,h.pc.live,df o h.fixed⟩,rfl,
    read_write_word _ _ _,setup,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.fixed⟩,?_⟩
  exact ⟨h.work,args.1⟩

end Discv5.Timers.X86_64
