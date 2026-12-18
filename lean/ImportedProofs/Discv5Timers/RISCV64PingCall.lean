import ImportedProofs.Discv5Timers.RISCV64Handoff

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

structure PingArgs (l : Layout) (j : Nat) (u : Machine) : Prop where
  first : u.regs.get? .x10 = some (l.scratch.base)
  second : u.regs.get? .x11 = some (node l j)
  third : u.regs.get? .x12 = some (513)
  fourth : u.regs.get? .x13 = some (0)
  fifth : u.regs.get? .x14 = some (0)

theorem ping_handoff (j : Nat) (o : Start p base l i b allocated code initial)
    (h : Pinned p base l i code initial (.ping j) s) (args : Args l i allocated s (.ping j))
    (guard : Guard p base initial s) :
    let u := request_startCall s base l.scratch.base (node l j)
    BodyReplay base (link initial) s (localTrace initial base l.scratch.base l.state i (.ping j)) u ∧
    Handoff p base l code initial s u (childPC base .request_start) (sitePC base (position (.allocation j))) ∧
    PingArgs l j u := by
  have path := request_start_call guard h.pc h.work args (o.aligned _)
  refine ⟨path.1,⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_⟩,?_⟩
  · simp (disch := decide) only [request_startCall,called,read_put_other,advance_other,h.sp]
  · unfold request_startCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 5 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold request_startCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · constructor <;> simp (disch := decide) only [request_startCall,called,read_put_other,advance_other]
  · simp (disch := decide) only [request_startCall,called,fixedRegs,read_put_other,advance_other]
    exact h.fixed
  · constructor
    all_goals simp (disch := decide) only [request_startCall,called,read_put_other,advance_other,advance_read]

end Discv5.Timers.RISCV64
