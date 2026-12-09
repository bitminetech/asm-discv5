import Proofs.Discv5WakeupRISCV64Scan

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem scan_entry {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 15 s)
    (state current : Address) (haveState : Gpr.read s .s1 = some state)
    (haveCurrent : Gpr.read s .s0 = some current) :
    ∃ t, Replay base (link initial) s [event base 15, event base 16, event base 17, event base 18] t ∧
      Cursor p initial base 19 t ∧ Gpr.read t .t1 = some (state + 233136#64) ∧
      Gpr.read t .t2 = some 32#64 ∧ Gpr.read t .s0 = some current ∧ t.mem = s.mem ∧
      ∀ reg : Gpr, reg ≠ .a7 → reg ≠ .t1 → reg ≠ .t2 → reg.read t = reg.read s := by
  obtain ⟨first, at16⟩ := cursor.upperAt (j:=16) entry .a7 57 rfl rfl
  let a := writeAdvance base 15 s .a7 233472#64 (sitePC base 16)
  have constant : Gpr.read a .a7 = some 233472#64 := Gpr.read_result _ _ _ _ _ _ (by decide)
  obtain ⟨second, at17⟩ := at16.addAt (j:=17) entry .a7 .a7 233472#64 (-336)
    ((Gpr.read_prepared _ _ _ _).trans constant) rfl rfl
  let b := writeAdvance base 16 a .a7 233136#64 (sitePC base 17)
  have offset : Gpr.read b .a7 = some 233136#64 := Gpr.read_result _ _ _ _ _ _ (by decide)
  have baseReg : Gpr.read b .s1 = some state := by
    unfold b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact haveState
  obtain ⟨third, at18⟩ := at17.binaryAt (j:=18) entry .add .t1 .s1 .a7 state 233136#64
    ((Gpr.read_prepared _ _ _ _).trans baseReg) ((Gpr.read_prepared _ _ _ _).trans offset) rfl rfl
  let c := writeAdvance base 17 b .t1 (state + 233136#64) (sitePC base 18)
  obtain ⟨fourth, done⟩ := at18.addAt (j:=19) entry .t2 .zero 0 32 rfl rfl rfl
  let t := writeAdvance base 18 c .t2 32#64 (sitePC base 19)
  refine ⟨t, first.append (second.append (third.append fourth)), done, ?_, ?_, ?_, ?_, ?_⟩
  · unfold t
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact Gpr.read_result _ _ _ _ _ _ (by decide)
  · exact Gpr.read_result _ _ _ _ _ _ (by decide)
  · unfold t c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide),
      Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact haveCurrent
  · simp only [t, c, b, a, advance_mem]
  · intro reg tmp ptr num
    unfold t c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ num, Gpr.read_other _ _ _ _ _ _ _ ptr,
      Gpr.read_other _ _ _ _ _ _ _ tmp, Gpr.read_other _ _ _ _ _ _ _ tmp]

end Discv5.Wakeup.RISCV64
