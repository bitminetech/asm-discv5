import ImportedProofs.Discv5RequestsResend.X86_64Exit
namespace Discv5.RequestsResend.X86_64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

structure ResultState (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop)
    (initial t : Cpu) : Prop where
  abi : Returned initial t
  effect : Round l code a (byteView initial.mem) (byteView t.mem) i 32

theorem exit_exit (o : Start l i a code initial)
    (h : Pinned l a code initial 32 (sitePC initial.rip 45) s)
    (guard : Guard initial s)
    (_access : True) :
    ∃ v, Replay initial.rip (continuation initial) s (finishTrace initial) v ∧ (byteView v.mem) = (byteView s.mem) ∧
      Returned initial v := by
  have ep : Epilogue l initial s := by
    exact ⟨h.pc,(by have e := congrArg (· + 8#64) (h.sp.trans o.sp.symm); simpa only [BitVec.sub_add_cancel] using e),h.live,h.fixed⟩
  obtain ⟨v,run,mem,abi,_⟩ := leave o ep ⟨o.space.upper_valid,h.frame.saved⟩ (h.cursor o guard).image
  have unchanged : (byteView v.mem) = (byteView s.mem) := by
    change v.mem = s.mem at mem
    rw [mem]
  exact ⟨v,run,unchanged,abi⟩


end Discv5.RequestsResend.X86_64
