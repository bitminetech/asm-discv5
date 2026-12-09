import Proofs.Discv5WakeupRISCV64Memory
import Proofs.Discv5WakeupRISCV64Minimum

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem Gpr.read_jump (s : Machine) (next : Address) (reg : Gpr) :
    reg.read (jumpTo s next) = reg.read s := by
  cases reg <;> simp (config := {decide := true}) only [jumpTo, Gpr.read, read_put_other]

theorem jump_mem (s : Machine) (next : Address) : (jumpTo s next).mem = s.mem := rfl

/-- Read the request state byte and branch only on that public byte. -/
theorem marker_branch {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 19 s)
    (pointer : Address) (havePointer : Gpr.read s .t1 = some pointer)
    (owned : (timerState p initial).Contains (pointer + 124#64)) :
    let marker := (view p s).byteAt (pointer + 124#64)
    ∃ t, Replay base (link initial) s [event base 19 (pointer + 124#64), event base 20] t ∧
      Cursor p initial base (if marker = 0 then 27 else 21) t ∧
      Gpr.read t .a4 = some (marker.zeroExtend 64) ∧ t.mem = s.mem ∧
      ∀ reg : Gpr, reg ≠ .a4 → reg.read t = reg.read s := by
  let marker := (view p s).byteAt (pointer + 124#64)
  have address : datum s (.Regidx (.t1 : Gpr).number) = pointer := by
    simp [datum, Gpr.number, Gpr.read] at havePointer ⊢
    rw [havePointer]
    rfl
  obtain ⟨read, at20⟩ := cursor.byteAt (j:=20) entry .a4 .t1 pointer 124
    ((Gpr.read_prepared _ _ _ _).trans havePointer) rfl rfl address owned
  let a := writeAdvance base 19 s .a4 (marker.zeroExtend 64) (sitePC base 20)
  have haveMarker : Gpr.read a .a4 = some (marker.zeroExtend 64) := Gpr.read_result _ _ _ _ _ _ (by decide)
  by_cases zero : marker = 0#8
  · obtain ⟨branch, done⟩ := at20.branchAt (j:=27) entry .a4 (marker.zeroExtend 64) true true 20
      ((Gpr.read_prepared _ _ _ _).trans haveMarker) rfl (by simp [zero]) (by decide +kernel)
    refine ⟨jumpTo a (sitePC base 27), read.append branch, ?_, ?_, ?_, ?_⟩
    · simpa [zero, a, marker] using done
    · rw [Gpr.read_jump]; exact haveMarker
    · rw [jump_mem, advance_mem]
    · intro reg other
      rw [Gpr.read_jump]
      exact Gpr.read_other _ _ _ _ _ _ _ other
  · have extended : marker.zeroExtend 64 ≠ 0#64 := by
      intro eq
      apply zero
      apply BitVec.eq_of_toNat_eq
      have observed := congrArg BitVec.toNat eq
      have bound := marker.isLt
      simpa only [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64),
        BitVec.toNat_ofNat] using observed
    obtain ⟨branch, done⟩ := at20.branchAt (j:=21) entry .a4 (marker.zeroExtend 64) true false 20
      ((Gpr.read_prepared _ _ _ _).trans haveMarker) rfl (by simp [extended]) (by decide +kernel)
    refine ⟨jumpTo a (sitePC base 21), read.append branch, ?_, ?_, ?_, ?_⟩
    · simpa [zero, a, marker] using done
    · rw [Gpr.read_jump]; exact haveMarker
    · rw [jump_mem, advance_mem]
    · intro reg other
      rw [Gpr.read_jump]
      exact Gpr.read_other _ _ _ _ _ _ _ other

end Discv5.Wakeup.RISCV64
