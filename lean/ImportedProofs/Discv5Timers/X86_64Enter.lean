import ImportedProofs.Discv5Timers.X86_64Start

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



theorem enter_step (o : Start l i b allocated code initial) :
    Pass auth c .enter initial (some (.check 0)) := by
  obtain ⟨_,d⟩ := o.data
  have time := d.core.now.trans d.clock
  have cur : Cursor initial 7 (frameState initial) :=
    ⟨(setup_cursor initial).1,o.entry.running,afterPush_image o.entry 6 (by decide)⟩
  have arg := (setup_cursor initial).2.2.2.2.1.trans o.work
  obtain ⟨tail,pc,m,sp,ptr,count,st,clock,work⟩ :=
    begin_run (state := l.state) (now := i.now) o.entry cur arg (by rw [byteView_read64]; exact d.core.state)
      (by rw [byteView_read64]; exact time)
  have safe := (Start.spill_safe (initial := initial)).trans
    (stable_begin initial.rip l.scratch.base l.state i.now (frameState initial))
  have top := (setup_cursor initial).2.1.trans o.sp
  refine local_step (op := .enter) trivial ((setup o.entry).append tail)
    (by intro e; cases e) ?_ ⟨⟨pc,sp.trans top,work,safe.fixed,?_,st,clock⟩,?_,count⟩
  · rw [memory_eq m]
    exact o.save.same o.envelope
  · rw [memory_eq m]
    exact fun _ _ => rfl
  · simpa [request,entryAt] using ptr

end Discv5.Timers.X86_64
