import ImportedProofs.Discv5OnPing.X86_64Probe

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)

variable {d : Table} {e : Probe} {y : Cpu}
variable (f : Front auth l i r d code initial) (path : ProbedPath l d initial e s t y)

include f path

theorem ProbedPath.frame : CallFrame l code (byteView (frameState initial).mem) (byteView y.mem) := by
  rw [path.state]
  exact (f.test_run path.field path.item).2.2

theorem ProbedPath.back :
    Back l initial (statusTarget (Table.status (byteView initial.mem) l d)) y := by
  have h := (f.test_run path.field path.item).2.1
  rw [path.state]
  exact ⟨rfl,h.sp,h.work,h.fixed,h.live,h.df⟩

theorem ProbedPath.continue_call (ok : selected t ≠ 0#64) : Back l initial 15 y := by
  have back := path.back f
  rw [← path.valid,statusTarget,if_neg ok] at back
  exact back

theorem ProbedPath.early (bad : selected t = 0#64) : Epilogue l initial y := by
  have back := path.back f
  rw [← path.valid,statusTarget,if_pos bad] at back
  exact ⟨back.pc,back.sp,back.live,back.fixed⟩

theorem ProbedPath.drop (bad : selected t = 0#64) :
    ∃ v, Replay initial.rip (continuation initial) y (finishTrace initial) v ∧
      v.mem = y.mem ∧ Returned initial v := by
  have o := f.origin
  have frame := path.frame f
  have loaded := o.loaded (s := y) (frame.image o.space o.save)
  exact leave o (path.early f bad) (frame.saved o.space) loaded

theorem ProbedPath.unchanged {v : Cpu} (eq : v.mem = y.mem) :
    Reply.Stable l (byteView initial.mem) (byteView v.mem) ∧
    (∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q) := by
  have frame : CallFrame l code (byteView (frameState initial).mem) (byteView v.mem) :=
    (path.frame f).trans (memory_frame eq)
  exact ⟨stable f.origin.space f.origin.save frame.partial,
    frame.image f.origin.space f.origin.save⟩

end Discv5.OnPing.X86_64
