import ImportedProofs.Discv5Timers.ARM64Handoff

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

structure AdvanceArgs (l : Layout) (k : Fin 4) (u : State) : Prop where
  first : u.readReg64 (.gpr 0) = l.scratch.base
  second : u.readReg64 (.gpr 1) = lookup l k.val

theorem advance_handoff (k : Fin 4) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.advance k.val) s) (args : Args l i allocated s (.advance k.val)) :
    let u := lookup_advanceCall initial.pc s
    Replay initial.pc (continuation initial) s (localTrace initial l.scratch.base l.state i (.advance k.val)) u ∧
    Handoff l code initial s u (childPC initial.pc .lookup_advance) (sitePC initial.pc (position (.nextLookup k.val))) ∧
    AdvanceArgs l k u := by
  have path := lookup_advance_call o.entry h.pc
  refine ⟨path,⟨⟨h.sp,h.pc.live⟩,rfl,rfl,fun _ _ => rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.fixed⟩,?_⟩
  exact ⟨h.work,args.1⟩

end Discv5.Timers.ARM64
