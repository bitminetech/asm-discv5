import Proofs.Discv5WakeupRISCV64Active
import Proofs.Discv5WakeupRISCV64Advance

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def markerAt (p : Placement) (s : Machine) (pointer : Address) := (view p s).byteAt (pointer + 124#64)
def deadlineAt (p : Placement) (s : Machine) (pointer : Address) := readWord p s (pointer + 128#64)
def selected (p : Placement) (s : Machine) (pointer current : Address) : Address :=
  if markerAt p s pointer = 0 then current
  else if deadlineAt p s pointer < current then deadlineAt p s pointer else current

def slotTrace (p : Placement) (s : Machine) (base pointer : Address) :=
  [event base 19 (pointer + 124#64), event base 20] ++
    (if markerAt p s pointer = 0 then [] else [event base 21 (pointer + 128#64)] ++ Selection.events .request base)

theorem same_view {p : Placement} {s t : Machine} (same : t.mem = s.mem) : view p t = view p s := by
  simp [view, same]

theorem select_slot {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 19 s)
    (pointer current : Address) (havePointer : Gpr.read s .t1 = some pointer)
    (haveCurrent : Gpr.read s .s0 = some current)
    (owned : (timerState p initial).Contains (pointer + 124#64))
    (span : Span (timerState p initial) (pointer + 128#64) 8)
    (aligned : (pointer + 128#64).toNat % 8 = 0) :
    ∃ t, Replay base (link initial) s (slotTrace p s base pointer) t ∧ Cursor p initial base 27 t ∧
      Gpr.read t .s0 = some (selected p s pointer current) ∧ t.mem = s.mem ∧
      ∀ reg : Gpr, reg ≠ .s0 → reg ≠ .a3 → reg ≠ .a4 → reg.read t = reg.read s := by
  obtain ⟨m, read, branch, marker, same, kept⟩ := marker_branch entry cursor pointer havePointer owned
  by_cases empty : markerAt p s pointer = 0#8
  · have byteEmpty : (view p s).byteAt (pointer + 124#64) = 0#8 := empty
    have at27 : Cursor p initial base 27 m := by simpa [byteEmpty] using branch
    refine ⟨m, ?_, at27, ?_, same, ?_⟩
    · simpa [slotTrace, empty] using read
    · simpa [selected, empty] using (kept .s0 (by decide)).trans haveCurrent
    · intro reg old tmp cand
      exact kept reg cand
  · have byteNonempty : (view p s).byteAt (pointer + 124#64) ≠ 0#8 := empty
    have at21 : Cursor p initial base 21 m := by simpa [byteNonempty] using branch
    have ptr : Gpr.read m .t1 = some pointer := (kept .t1 (by decide)).trans havePointer
    have cur : Gpr.read m .s0 = some current := (kept .s0 (by decide)).trans haveCurrent
    obtain ⟨t, run, done, result, memory, unchanged⟩ := active_slot entry at21 pointer current ptr cur span aligned
    have deadline : deadlineAt p m pointer = deadlineAt p s pointer := by
      simp [deadlineAt, readWord, Discv5.Action.RISCV64.readWord, same_view same]
    refine ⟨t, ?_, done, ?_, memory.trans same, ?_⟩
    · simpa [slotTrace, empty] using read.append run
    · change readWord p m (pointer + 128#64) = readWord p s (pointer + 128#64) at deadline
      rw [deadline] at result
      simpa [selected, empty, deadlineAt] using result
    · intro reg old tmp cand
      exact (unchanged reg old tmp cand).trans (kept reg cand)


theorem one_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 19 s)
    (pointer current count : Address) (havePointer : Gpr.read s .t1 = some pointer)
    (haveCurrent : Gpr.read s .s0 = some current) (haveCount : Gpr.read s .t2 = some count)
    (owned : (timerState p initial).Contains (pointer + 124#64))
    (span : Span (timerState p initial) (pointer + 128#64) 8)
    (aligned : (pointer + 128#64).toNat % 8 = 0) :
    ∃ t, Replay base (link initial) s (slotTrace p s base pointer ++ [event base 27, event base 28, event base 29]) t ∧
      Cursor p initial base (if count - 1#64 = 0#64 then 30 else 19) t ∧
      Gpr.read t .s0 = some (selected p s pointer current) ∧
      Gpr.read t .t1 = some (pointer + 152#64) ∧ Gpr.read t .t2 = some (count - 1#64) ∧
      t.mem = s.mem ∧ ∀ reg : Gpr, reg ≠ .s0 → reg ≠ .a3 → reg ≠ .a4 →
        reg ≠ .t1 → reg ≠ .t2 → reg.read t = reg.read s := by
  obtain ⟨m, read, at27, selectedValue, same, kept⟩ :=
    select_slot entry cursor pointer current havePointer haveCurrent owned span aligned
  have ptr : Gpr.read m .t1 = some pointer := (kept .t1 (by decide) (by decide) (by decide)).trans havePointer
  have num : Gpr.read m .t2 = some count := (kept .t2 (by decide) (by decide) (by decide)).trans haveCount
  obtain ⟨t, advance, finish, nextPointer, nextCount, memory, stable⟩ := advance_slot entry at27 pointer count ptr num
  refine ⟨t, read.append advance, finish, ?_, nextPointer, nextCount, memory.trans same, ?_⟩
  · exact (stable .s0 (by decide) (by decide)).trans selectedValue
  · intro reg time temp deadline ptr num
    exact (stable reg ptr num).trans (kept reg time temp deadline)

end Discv5.Wakeup.RISCV64
