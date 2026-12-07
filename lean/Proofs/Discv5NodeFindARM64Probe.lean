import Proofs.Discv5NodeFindARM64Prepare
import Proofs.Discv5NodeFindARM64Call

namespace Discv5.NodeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def probeTrace (s : State) (index : Nat) : List Access :=
  let p := slotAddress (table s) index
  [⟨sitePC s.pc 12, some (p + 104#64, 1), none⟩, event s.pc 13] ++
  if occupied s.mem p then
    [event s.pc 14, event s.pc 15, event s.pc 16, event s.pc 17] ++
      compareEvents s.pc (p + 0#64) (needle s) ++ [event s.pc 18]
  else []

private theorem match_active (s : State) (i : Nat)
    (active : occupied s.mem (slotAddress (table s) i) = true) :
    qualifies (request s) (slotData s i) =
      (Discv5.Reference.byteEqual (slotData s i).identifier (request s) 32 == 1#64) := by
  change (occupied s.mem (slotAddress (table s) i) &&
      (Discv5.Reference.byteEqual (slotData s i).identifier (request s) 32 == 1#64)) = _
  rw [active]
  rfl

private theorem equal_or_zero (a b : Nat → BitVec 8) (n : Nat) :
    (Discv5.Reference.byteEqual a b n == 0#64) = !(Discv5.Reference.byteEqual a b n == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

theorem probe {initial first : State} (callee : CheckedCompare) (entry : Entry initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial first 12 index count) :
    ∃ t, Replay initial.pc (returnPC initial) first
      (probeTrace initial index ++
        if qualifies (request initial) (slotData initial index) then [event initial.pc 19, event initial.pc 20] else []) t ∧
      (if qualifies (request initial) (slotData initial index) then
        Cursor initial 25 t ∧ t.readReg64 .x0 = slotAddress (table initial) index
       else LoopState initial t 21 index count) := by
  let p := slotAddress (table initial) index
  let marker := initial.mem.read8 (p + 104#64)
  have readable : first.mem.canRead (p + 104#64) 1 = true := by
    rw [ready.cursor.mem]
    exact (marker_spill entry listed).1
  have address : first.readReg64 (.gpr 20) + 104#64 = p + 104#64 := by rw [ready.slot]
  obtain ⟨h12, c13⟩ := ready.cursor.loadByteAt (j := 13) entry 9 20 104 (p + 104#64)
    (by decide) (by decide) address readable rfl rfl
  let tested := writeAt first 9 ((first.mem.read8 (p + 104#64)).zeroExtend 64) (sitePC initial.pc 13)
  have markerTest : tested.readReg .W32 (.gpr 9) = marker.zeroExtend 64 := by
    have reg := write_same first 9 ((first.mem.read8 (p + 104#64)).zeroExtend 64) (sitePC initial.pc 13) (by decide)
    change ((tested.readReg64 (.gpr 9)).truncate 32).zeroExtend 64 = _
    have same : (spilled initial).read8 (p + 104#64) = marker := (marker_spill entry listed).2
    rw [reg, ready.cursor.mem, same]
    simp [marker]
  by_cases free : marker = 0#8
  · have test : (tested.readReg .W32 (.gpr 9) == 0#64) = true := by rw [markerTest, free]; rfl
    obtain ⟨h13, c21⟩ := c13.cbzAt (j := 21) entry .W32 9 32 true rfl test rfl
    have inactive : occupied initial.mem p = false := by
      change (marker != 0#8) = false
      simp [free]
    have reject : qualifies (request initial) (slotData initial index) = false := by
      change (occupied initial.mem p && _) = false
      rw [inactive]
      rfl
    refine ⟨tested.setPC (sitePC initial.pc 21), ?_, ?_⟩
    · have path := h12.append h13
      simpa [probeTrace, p, inactive, reject, event] using path
    · rw [reject]
      exact ⟨c21, ready.needle, ready.slot, ready.count⟩
  · have test : (tested.readReg .W32 (.gpr 9) == 0#64) = false := by
      rw [markerTest]
      apply beq_eq_false_iff_ne.mpr
      intro hz
      exact free (by simpa using congrArg (BitVec.setWidth 8) hz)
    obtain ⟨h13, c14⟩ := c13.cbzAt (j := 14) entry .W32 9 32 false rfl test rfl
    obtain ⟨h14, c15⟩ := c14.moveAt (j := 15) entry 0 20 (by decide) (by decide) rfl rfl
    obtain ⟨h15, c16⟩ := c15.moveAt (j := 16) entry 1 19 (by decide) (by decide) rfl rfl
    obtain ⟨h16, c17⟩ := c16.constantAt (j := 17) entry 2 32 (by decide) (by decide) rfl rfl
    have active : occupied initial.mem p = true := by
      change (marker != 0#8) = true
      simp [free]
    obtain ⟨u, callee, c18, result, same⟩ :=
      call_compare callee entry c17 index listed active
        (by change first.readReg64 (.gpr 20) = p + 0#64; rw [BitVec.add_zero]; exact ready.slot) ready.needle rfl
    have identifier : u.readReg64 (.gpr 19) = needle initial :=
      (same 19 (by decide) (by decide)).trans ready.needle
    have slot : u.readReg64 (.gpr 20) = p :=
      (same 20 (by decide) (by decide)).trans ready.slot
    have remains : u.readReg64 (.gpr 21) = BitVec.ofNat 64 count :=
      (same 21 (by decide) (by decide)).trans ready.count
    have probeResult : (u.readReg .W64 .x0 == 0#64) =
        !(qualifies (request initial) (slotData initial index)) := by
      change (u.readReg64 .x0 == 0#64) = _
      rw [result, match_active initial index active, equal_or_zero]
    have prefixRun := (((h12.append h13).append h14).append h15).append (h16.append callee)
    cases q : qualifies (request initial) (slotData initial index)
    · obtain ⟨h18, c21⟩ := c18.cbzAt (j := 21) entry .W64 0 12 true rfl
        (probeResult.trans (congrArg Bool.not q)) rfl
      refine ⟨u.setPC (sitePC initial.pc 21), ?_, ?_⟩
      · simpa [probeTrace, p, active, q, event, List.append_assoc] using prefixRun.append h18
      · simp only [Bool.false_eq_true, if_false]
        exact ⟨c21, identifier, slot, remains⟩
    · obtain ⟨h18, c19⟩ := c18.cbzAt (j := 19) entry .W64 0 12 false rfl
        (probeResult.trans (congrArg Bool.not q)) rfl
      obtain ⟨h19, c20⟩ := c19.moveAt (j := 20) entry 0 20 (by decide) (by decide) rfl rfl
      obtain ⟨h20, c25⟩ := c20.jumpAt (j := 25) entry 20 rfl rfl
      let selected := writeAt (u.setPC (sitePC initial.pc 19)) 0
        ((u.setPC (sitePC initial.pc 19)).readReg64 (.gpr 20)) (sitePC initial.pc 20)
      refine ⟨selected.setPC (sitePC initial.pc 25), ?_, ?_⟩
      · simpa [probeTrace, p, active, q, event, List.append_assoc] using
          prefixRun.append ((h18.append h19).append h20)
      · simp only [if_pos rfl]
        have selectedEq : (u.setPC (sitePC initial.pc 19)).readReg64 (.gpr 20) = p := slot
        refine ⟨?_, ?_⟩
        · exact c25
        · change selected.readReg64 .x0 = p
          exact (write_same (u.setPC (sitePC initial.pc 19)) 0 _ _ (by decide)).trans selectedEq

end Discv5.NodeFind.ARM64
