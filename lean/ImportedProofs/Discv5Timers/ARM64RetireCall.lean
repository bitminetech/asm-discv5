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

structure RetireArgs (l : Layout) (i : Input) (r : Fin 32) (u : State) : Prop where
  first : u.readReg64 (.gpr 0) = l.scratch.base
  second : u.readReg64 (.gpr 1) = request l r.val
  third : u.readReg64 (.gpr 2) = (i.request r.val).answered

theorem retire_handoff (r : Fin 32) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.retire r.val) s) (args : Args l i allocated s (.retire r.val)) :
    let u := request_endCall initial.pc s
    Replay initial.pc (continuation initial) s (localTrace initial l.scratch.base l.state i (.retire r.val)) u ∧
    Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc (position (.nextRequest r.val))) ∧
    RetireArgs l i r u := by
  have path := request_end_call o.entry h.pc
  refine ⟨path,⟨⟨h.sp,h.pc.live⟩,rfl,rfl,fun _ _ => rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.fixed⟩,?_⟩
  exact ⟨h.work,args.1.1,args.2⟩

end Discv5.Timers.ARM64
