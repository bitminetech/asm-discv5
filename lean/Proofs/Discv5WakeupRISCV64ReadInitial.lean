import Proofs.Discv5WakeupRISCV64Geometry
import Proofs.Discv5WakeupRISCV64Refresh

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem datum_s10 (s : Machine) (value : Address) (known : Gpr.read s .s10 = some value) :
    datum s (.Regidx (.s10 : Gpr).number) = value := by
  simp [datum, Gpr.number, Gpr.read] at known ⊢
  rw [known]
  rfl

theorem datum_s1 (s : Machine) (value : Address) (known : Gpr.read s .s1 = some value) :
    datum s (.Regidx (.s1 : Gpr).number) = value := by
  simp [datum, Gpr.number, Gpr.read] at known ⊢
  rw [known]
  rfl

theorem read_initial {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 6 s)
    (scratchAddr state : Address) (haveScratch : Gpr.read s .s10 = some scratchAddr)
    (stateValue : readWord p s (scratchAddr + 8#64) = state)
    (descriptor : Span (timerDescriptor initial) (scratchAddr + 8#64) 8)
    (descriptorAlign : (scratchAddr + 8#64).toNat % 8 = 0)
    (pingSpan : Span (timerState p initial) (state + 160#64) 8)
    (pingAlign : (state + 160#64).toNat % 8 = 0)
    (refreshSpan : Span (timerState p initial) (state + 168#64) 8)
    (refreshAlign : (state + 168#64).toNat % 8 = 0) :
    let ping := readWord p s (state + 160#64)
    let refresh := readWord p s (state + 168#64)
    ∃ t, Replay base (link initial) s [event base 6 (scratchAddr + 8#64), event base 7 (state + 160#64),
        event base 8 (state + 168#64)] t ∧ Cursor p initial base 9 t ∧
      Gpr.read t .s1 = some state ∧ Gpr.read t .s0 = some ping ∧ Gpr.read t .a4 = some refresh ∧
      t.mem = s.mem ∧ ∀ reg : Gpr, reg ≠ .s1 → reg ≠ .s0 → reg ≠ .a4 → reg.read t = reg.read s := by
  let ping := readWord p s (state + 160#64)
  let refresh := readWord p s (state + 168#64)
  obtain ⟨first, at7⟩ := cursor.wordAt (j:=7) entry .s1 .s10 scratchAddr 8
    ((Gpr.read_prepared _ _ _ _).trans haveScratch) rfl rfl (datum_s10 _ _ haveScratch)
    (.inr (.inl descriptor)) descriptorAlign
  simp only [show (8 : BitVec 12).signExtend 64 = 8#64 from rfl] at first at7
  rw [stateValue] at first at7
  let a := writeAdvance base 6 s .s1 state (sitePC base 7)
  have stateReg : Gpr.read a .s1 = some state := Gpr.read_result _ _ _ _ _ _ (by decide)
  obtain ⟨second, at8⟩ := at7.wordAt (j:=8) entry .s0 .s1 state 160
    ((Gpr.read_prepared _ _ _ _).trans stateReg) rfl rfl (datum_s1 _ _ stateReg)
    (.inr (.inr pingSpan)) pingAlign
  have aMem : a.mem = s.mem := advance_mem _ _ _ _ _ _
  have pingSame : readWord p a (state + 160#64) = ping := by
    simp [ping, readWord, Discv5.Action.RISCV64.readWord, same_view aMem]
  simp only [show (160 : BitVec 12).signExtend 64 = 160#64 from rfl] at second at8
  rw [pingSame] at second at8
  let b := writeAdvance base 7 a .s0 ping (sitePC base 8)
  have bState : Gpr.read b .s1 = some state := (Gpr.read_other _ _ _ _ _ _ _ (by decide)).trans stateReg
  obtain ⟨third, done⟩ := at8.wordAt (j:=9) entry .a4 .s1 state 168
    ((Gpr.read_prepared _ _ _ _).trans bState) rfl rfl (datum_s1 _ _ bState)
    (.inr (.inr refreshSpan)) refreshAlign
  have bMem : b.mem = s.mem := (advance_mem _ _ _ _ _ _).trans aMem
  have refreshSame : readWord p b (state + 168#64) = refresh := by
    simp [refresh, readWord, Discv5.Action.RISCV64.readWord, same_view bMem]
  simp only [show (168 : BitVec 12).signExtend 64 = 168#64 from rfl] at third done
  rw [refreshSame] at third done
  let t := writeAdvance base 8 b .a4 refresh (sitePC base 9)
  refine ⟨t, first.append (second.append third), done, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Gpr.read_other _ _ _ _ _ _ _ (by decide)).trans bState
  · exact (Gpr.read_other _ _ _ _ _ _ _ (by decide)).trans (Gpr.read_result _ _ _ _ _ _ (by decide))
  · exact Gpr.read_result _ _ _ _ _ _ (by decide)
  · exact (advance_mem _ _ _ _ _ _).trans bMem
  · intro reg one two three
    unfold t b a
    rw [Gpr.read_other _ _ _ _ _ _ _ three, Gpr.read_other _ _ _ _ _ _ _ two,
      Gpr.read_other _ _ _ _ _ _ _ one]

end Discv5.Wakeup.RISCV64
