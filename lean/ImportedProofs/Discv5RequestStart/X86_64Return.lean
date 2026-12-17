import ImportedProofs.Discv5RequestStart.X86_64Exit
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

structure ResultState (l : Layout) (i : Input) (a : Args) (code : Address → Prop)
    (initial t : Cpu) : Prop where
  abi : Returned initial t
  value : t.regs.rax = (reference l a i (byteView initial.mem)).address
  effect : Outcome l a i code (byteView initial.mem) (byteView t.mem)

theorem full_exit (o : Start l i a code initial)
    (h : Pinned l a code initial 32 (sitePC initial.rip 20) s)
    (guard : Guard initial s)
    (_access : True) :
    ∃ v, Replay initial.rip (continuation initial) s (fullTrace initial.rip ++ finishTrace initial) v ∧ (byteView v.mem) = (byteView s.mem) ∧
      Returned initial v ∧ v.regs.rax = 0 := by
  have path := (full_run o.entry (h.cursor o guard) (o.valid _)).1
  have ep : Epilogue l initial (full initial.rip s) := by
    exact ⟨rfl,(by have e := congrArg (· + 8#64) (h.sp.trans o.sp.symm); simpa only [BitVec.sub_add_cancel] using e),h.live,h.fixed⟩
  obtain ⟨v,run,mem,abi,res⟩ := leave o ep ⟨o.space.upper_valid,h.frame.saved⟩ (h.cursor o guard).image
  have unchanged : (byteView v.mem) = (byteView s.mem) := by
    change v.mem = s.mem at mem
    rw [mem]
  refine ⟨v,path.append run,unchanged,abi,res.trans ?_⟩
  rfl

theorem found_exit (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 60) s)
    (guard : Guard initial s)
    (_access : True) :
    ∃ v, Replay initial.rip (continuation initial) s ([event initial.rip 60] ++ finishTrace initial) v ∧ (byteView v.mem) = (byteView s.mem) ∧
      Returned initial v ∧ v.regs.rax = (record l j.val).base := by
  have path := (found_run o.entry (h.cursor o guard)).1
  have ep : Epilogue l initial (found initial.rip s) := by
    exact ⟨rfl,(by have e := congrArg (· + 8#64) (h.sp.trans o.sp.symm); simpa only [BitVec.sub_add_cancel] using e),h.live,h.fixed⟩
  obtain ⟨v,run,mem,abi,res⟩ := leave o ep ⟨o.space.upper_valid,h.frame.saved⟩ (h.cursor o guard).image
  have unchanged : (byteView v.mem) = (byteView s.mem) := by
    change v.mem = s.mem at mem
    rw [mem]
  refine ⟨v,path.append run,unchanged,abi,res.trans ?_⟩
  exact h.slot


end Discv5.RequestStart.X86_64
