import Proofs.Discv5WakeupRISCV64Minimum
import Proofs.Discv5WakeupRISCV64Control

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- The fixed-stride loop update has a public counter-controlled exit. -/
theorem advance_slot {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 27 s)
    (pointer count : Address) (havePointer : Gpr.read s .t1 = some pointer)
    (haveCount : Gpr.read s .t2 = some count) :
    ∃ t, Replay base (link initial) s [event base 27, event base 28, event base 29] t ∧
      Cursor p initial base (if count - 1#64 = 0#64 then 30 else 19) t ∧
      Gpr.read t .t1 = some (pointer + 152) ∧ Gpr.read t .t2 = some (count - 1) ∧
      t.mem = s.mem ∧ ∀ reg : Gpr, reg ≠ .t1 → reg ≠ .t2 → Gpr.read t reg = Gpr.read s reg := by
  obtain ⟨first, at28⟩ := cursor.addAt (j:=28) entry .t1 .t1 pointer 152
    ((Gpr.read_prepared _ _ _ _).trans havePointer) rfl rfl
  let a := writeAdvance base 27 s .t1 (pointer + 152#64) (sitePC base 28)
  have acount : Gpr.read a .t2 = some count :=
    (Gpr.read_other _ _ _ _ _ _ _ (by decide)).trans haveCount
  obtain ⟨second, at29⟩ := at28.addAt (j:=29) entry .t2 .t2 count (-1)
    ((Gpr.read_prepared _ _ _ _).trans acount) rfl rfl
  have decrement : count + (-1 : BitVec 12).signExtend 64 = count - 1 := by
    change count + (-1#64) = count - 1
    exact (BitVec.sub_eq_add_neg _ _).symm
  rw [decrement] at second at29
  let b := writeAdvance base 28 a .t2 (count - 1) (sitePC base 29)
  have bcount : Gpr.read b .t2 = some (count - 1) := Gpr.read_result _ _ _ _ _ _ (by decide)
  by_cases last : count - 1#64 = 0#64
  · obtain ⟨third, finish⟩ := at29.branchAt (j:=30) entry .t2 (count - 1) false false (-30)
      ((Gpr.read_prepared _ _ _ _).trans bcount) rfl (by simp [last]) (by decide +kernel)
    refine ⟨jumpTo b (sitePC base 30), first.append (second.append third), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [last, b, a] using finish
    · have value : Gpr.read b .t1 = some (pointer + 152#64) := by
        unfold b a
        rw [Gpr.read_other _ _ _ _ _ _ _ (by decide)]
        exact Gpr.read_result _ _ _ _ _ _ (by decide)
      simpa [jumpTo, Gpr.read, read_put_other] using value
    · simpa [jumpTo, Gpr.read, read_put_other] using bcount
    · simp [jumpTo, b, a, advance_mem, put]
    · intro reg other1 other2
      have value : Gpr.read b reg = Gpr.read s reg := by
        unfold b a
        rw [Gpr.read_other _ _ _ _ _ _ _ other2, Gpr.read_other _ _ _ _ _ _ _ other1]
      cases reg <;> simp_all [jumpTo, Gpr.read, read_put_other]
  · obtain ⟨third, finish⟩ := at29.branchAt (j:=19) entry .t2 (count - 1) false true (-30)
      ((Gpr.read_prepared _ _ _ _).trans bcount) rfl (by simp [last]) (by decide +kernel)
    refine ⟨jumpTo b (sitePC base 19), first.append (second.append third), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [last, b, a] using finish
    · have value : Gpr.read b .t1 = some (pointer + 152#64) := by
        unfold b a
        rw [Gpr.read_other _ _ _ _ _ _ _ (by decide)]
        exact Gpr.read_result _ _ _ _ _ _ (by decide)
      simpa [jumpTo, Gpr.read, read_put_other] using value
    · simpa [jumpTo, Gpr.read, read_put_other] using bcount
    · simp [jumpTo, b, a, advance_mem, put]
    · intro reg other1 other2
      have value : Gpr.read b reg = Gpr.read s reg := by
        unfold b a
        rw [Gpr.read_other _ _ _ _ _ _ _ other2, Gpr.read_other _ _ _ _ _ _ _ other1]
      cases reg <;> simp_all [jumpTo, Gpr.read, read_put_other]

end Discv5.Wakeup.RISCV64
