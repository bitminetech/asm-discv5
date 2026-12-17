import ImportedProofs.Discv5Timers.RISCV64Start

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

theorem enter_step (o : Start p base l i b allocated code initial)
    (g8 : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
      WordRead p t (l.scratch.base+8))
    (g24 : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
      WordRead p t (l.scratch.base+24)) :
    Pass c .enter initial (some (.check 0)) := by
  obtain ⟨_,d⟩ := o.data
  have time := d.core.now.trans d.clock
  have cur := (setup_cursor p initial base).1
  have arg := (setup_cursor p initial base).2.2.2.1.trans o.work
  obtain ⟨tail,_,pc,m,sp,ptr,count,st,clock,work⟩ :=
    begin_run (state := l.state) (now := i.now) o.region cur arg (by rw [← view_word]; exact d.core.state) g8
      (by rw [← view_word]; exact time) g24
  have safe := o.spill_safe.trans
    (stable_begin base l.scratch.base l.state i.now (pushState p initial base 13))
  have top := (setup_cursor p initial base).2.1.trans (congrArg some o.sp)
  refine local_step (op := .enter) trivial ((setup o.entry).1.append tail)
    (by intro e; cases e) ?_ ⟨⟨pc,sp.trans top,work,safe.fixed,safe.known o.entry.saved,?_,st,clock⟩,?_,count⟩
  · rw [memory_eq m p]
    exact o.save.same o.envelope
  · rw [memory_eq m p]
    exact fun _ _ => rfl
  · simpa [request,entryAt] using ptr

end Discv5.Timers.RISCV64
