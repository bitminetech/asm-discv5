import ImportedProofs.Discv5Timers.ARM64Start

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

theorem enter_step (o : Start l i b allocated code initial)
    (g8 : (pushed initial 6).mem.canRead (l.scratch.base+8) 8 = true)
    (g24 : (pushed initial 6).mem.canRead (l.scratch.base+24) 8 = true) :
    Pass c .enter initial (some (.check 0)) := by
  obtain ⟨_,d⟩ := o.data
  have time := d.core.now.trans d.clock
  have cur : Cursor initial 7 (pushed initial 6) :=
    ⟨(setup_cursor initial).1,o.entry.running,caller_image_after_pushes (bytes := savedBytes initial 6)
      o.entry (by rw [saved_length])⟩
  have arg := (setup_cursor initial).2.2.2.2.1.trans o.work
  obtain ⟨tail,pc,m,sp,ptr,count,st,clock,work⟩ :=
    begin_run o.entry cur arg d.core.state g8
      time g24
  have safe := (Start.spill_safe (initial := initial)).trans
    (stable_begin initial.pc l.scratch.base l.state i.now (pushed initial 6))
  have top := (setup_cursor initial).2.1.trans o.sp
  refine local_step (op := .enter) trivial ((setup o.entry).append tail)
    (by intro e; cases e) ?_ ⟨⟨pc,sp.trans top,work,safe.fixed,?_,st,clock⟩,?_,count⟩
  · rw [memory_eq m]
    exact o.save.same o.envelope
  · rw [memory_eq m]
    exact fun _ _ => rfl
  · simpa [request,entryAt] using ptr

end Discv5.Timers.ARM64
