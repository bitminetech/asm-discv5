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

structure PingArgs (l : Layout) (j : Nat) (u : State) : Prop where
  first : u.readReg64 (.gpr 0) = l.scratch.base
  second : u.readReg64 (.gpr 1) = node l j
  third : u.readReg64 (.gpr 2) = 513
  fourth : u.readReg64 (.gpr 3) = 0
  fifth : u.readReg64 (.gpr 4) = 0

theorem ping_handoff (j : Nat) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.ping j) s) (args : Args l i allocated s (.ping j)) :
    let u := request_startCall initial.pc s
    Replay initial.pc (continuation initial) s (localTrace initial l.scratch.base l.state i (.ping j)) u ∧
    Handoff l code initial s u (childPC initial.pc .request_start) (sitePC initial.pc (position (.allocation j))) ∧
    PingArgs l j u := by
  have path := request_start_call o.entry h.pc
  refine ⟨path,⟨⟨h.sp,h.pc.live⟩,rfl,rfl,fun _ _ => rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.fixed⟩,?_⟩
  exact ⟨h.work,args,rfl,rfl,rfl⟩

end Discv5.Timers.ARM64
