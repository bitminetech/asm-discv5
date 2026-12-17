import ImportedProofs.Discv5RequestsResend.ARM64Exit
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

structure ResultState (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop)
    (initial t : State) : Prop where
  abi : Returned initial t
  effect : Round l code a initial.mem t.mem i 32

theorem exit_exit (o : Start l i a code initial)
    (h : Pinned l a code initial 32 (sitePC initial.pc 48) s)
    (guard : Guard initial s)
    (access : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) s (finishTrace initial) v ∧ v.mem = s.mem ∧
      Returned initial v := by
  have ep : Epilogue l initial s := by
    exact ⟨h.pc,h.sp,h.live,h.fixed⟩
  obtain ⟨v,run,mem,abi,_⟩ := leave o ep ⟨o.space.upper_valid,h.frame.saved⟩ (h.cursor o guard).image access
  have unchanged : v.mem = s.mem := by
    change v.mem = s.mem at mem
    exact mem
  exact ⟨v,run,unchanged,abi⟩


end Discv5.RequestsResend.ARM64
