import ImportedProofs.Discv5OnPing.ARM64Probe

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

variable {d : Table} {e : Probe} {y : State}
variable (f : Front l i r d code initial) (path : ProbedPath l d initial e s t y)

include f path

theorem ProbedPath.frame : CallFrame l code (pushed initial 6).mem y.mem := by
  rw [path.state]
  exact (f.test_run path.field path.item).2.2

theorem ProbedPath.back :
    Back l initial (statusTarget (Table.status initial.mem l d)) y := by
  have h := (f.test_run path.field path.item).2.1
  rw [path.state]
  exact ⟨rfl,h.sp,h.work,h.fixed,h.live⟩

theorem ProbedPath.continue_call (ok : selected t ≠ 0#64) : Back l initial 14 y := by
  have back := path.back f
  rw [← path.valid,statusTarget,if_neg ok] at back
  exact back

theorem ProbedPath.early (bad : selected t = 0#64) : Epilogue l initial y := by
  have back := path.back f
  rw [← path.valid,statusTarget,if_pos bad] at back
  exact ⟨back.pc,back.sp,back.live,back.fixed⟩

theorem ProbedPath.drop (bad : selected t = 0#64)
    (read : ∀ q, (stack initial).Contains q → y.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) y (finishTrace initial) v ∧
      v.mem = y.mem ∧ Returned initial v := by
  have o := f.origin
  have frame := path.frame f
  have exec : ∀ j : Site, y.mem.canExec (sitePC initial.pc j) 4 = true := by
    rw [path.state]
    exact f.test s e.field path.field t e.item path.item
  have loaded := o.loaded (s := y) (frame.image o.space o.save) exec
  exact leave o (path.early f bad) (frame.saved o.space) loaded read

theorem ProbedPath.unchanged {v : State} (eq : v.mem = y.mem) :
    Reply.Stable l initial.mem v.mem ∧
    (∀ q, code q → v.mem.read8 q = initial.mem.read8 q) := by
  have frame : CallFrame l code (pushed initial 6).mem v.mem :=
    (path.frame f).trans (memory_frame eq)
  exact ⟨stable f.origin.space f.origin.save frame.partial,
    frame.image f.origin.space f.origin.save⟩

end Discv5.OnPing.ARM64
