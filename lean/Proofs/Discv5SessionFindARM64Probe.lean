import Proofs.Discv5SessionFindARM64Prepare
import Proofs.Discv5SessionFindARM64Call

namespace Discv5.SessionFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 5500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def fieldResult (s : State) (i : Nat) (ep : Bool) : Address :=
  Discv5.Reference.byteEqual (slotBytes s i ep) (inputBytes s ep) 32

def fieldMatches (s : State) (i : Nat) (ep : Bool) : Bool := fieldResult s i ep == 1#64

theorem qualifies_eq (s : State) (i : Nat) :
    qualifies (request s) (endpointBytes s) (slotData s i) =
      (occupied s.mem (slotAddress (table s) i) && fieldMatches s i false && fieldMatches s i true) := rfl

def idTrace (s : State) (p : Address) : List Access :=
  [event s.pc 19, event s.pc 20, event s.pc 21, event s.pc 22] ++
    compareEvents s.pc (p + 0#64) (needle s) ++ [event s.pc 23]

def endpointTrace (s : State) (p : Address) : List Access :=
  [event s.pc 24, event s.pc 25, event s.pc 26, event s.pc 27] ++
    compareEvents s.pc (p + 32#64) (endpoint s) ++ [event s.pc 28]

def probeTrace (s : State) (i : Nat) : List Access :=
  let p := slotAddress (table s) i
  [⟨sitePC s.pc 17, some (p + 64#64, 8), none⟩, event s.pc 18] ++
    if occupied s.mem p then idTrace s p ++
      (if fieldMatches s i false then endpointTrace s p else [])
    else []

private theorem zeroTest (s : State) (i : Nat) (ep : Bool) :
    (fieldResult s i ep == 0#64) = !(fieldMatches s i ep) := by
  unfold fieldMatches fieldResult Discv5.Reference.byteEqual
  split <;> rfl

theorem compare_identifier {initial s : State} (callee : CheckedCompare) (entry : Entry initial)
    {i n : Nat} (listed : i < slotCount)
    (active : occupied initial.mem (slotAddress (table initial) i) = true)
    (ready : LoopState initial s 19 i n) :
    ∃ t, Replay initial.pc (returnPC initial) s (idTrace initial (slotAddress (table initial) i)) t ∧
      LoopState initial t (if fieldMatches initial i false then 24 else 31) i n := by
  obtain ⟨h19, c20⟩ := ready.cursor.moveAt (j := 20) entry 0 21 (by decide) (by decide) rfl rfl
  obtain ⟨h20, c21⟩ := c20.moveAt (j := 21) entry 1 19 (by decide) (by decide) rfl rfl
  obtain ⟨h21, c22⟩ := c21.constantAt (j := 22) entry 2 32 (by decide) (by decide) rfl rfl
  obtain ⟨u, called, resumeAt, value, high⟩ := call_compare callee entry false c22 i listed active
    (by change s.readReg64 (.gpr 21) = slotAddress (table initial) i + 0#64; rw [BitVec.add_zero]; exact ready.slot)
    ready.needle rfl
  have sameNeedle := (high 19 (by decide) (by decide)).trans ready.needle
  have sameEndpoint := (high 20 (by decide) (by decide)).trans ready.endpoint
  have sameSlot := (high 21 (by decide) (by decide)).trans ready.slot
  have sameCount := (high 22 (by decide) (by decide)).trans ready.count
  have test : (u.readReg .W64 .x0 == 0#64) = !(fieldMatches initial i false) := by
    change (u.readReg64 .x0 == 0#64) = _
    rw [value]
    exact zeroTest initial i false
  have first := h19.append (h20.append (h21.append called))
  cases equal : fieldMatches initial i false
  · obtain ⟨h23, cursor⟩ := resumeAt.cbzAt (j := 31) entry .W64 0 32 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨u.setPC (sitePC initial.pc 31), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using first.append h23
    · exact ⟨cursor, sameNeedle, sameEndpoint, sameSlot, sameCount⟩
  · obtain ⟨h23, cursor⟩ := resumeAt.cbzAt (j := 24) entry .W64 0 32 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨u.setPC (sitePC initial.pc 24), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using first.append h23
    · exact ⟨cursor, sameNeedle, sameEndpoint, sameSlot, sameCount⟩

theorem compare_endpoint {initial s : State} (callee : CheckedCompare) (entry : Entry initial)
    {i n : Nat} (listed : i < slotCount)
    (active : occupied initial.mem (slotAddress (table initial) i) = true)
    (ready : LoopState initial s 24 i n) :
    ∃ t, Replay initial.pc (returnPC initial) s
      (endpointTrace initial (slotAddress (table initial) i) ++
        if fieldMatches initial i true then [event initial.pc 29, event initial.pc 30] else []) t ∧
      (if fieldMatches initial i true then Cursor initial 35 t ∧
          t.readReg64 .x0 = slotAddress (table initial) i
        else LoopState initial t 31 i n) := by
  obtain ⟨h24, c25⟩ := ready.cursor.addAt (j := 25) entry 0 21 32 (by decide) (by decide) rfl rfl
  obtain ⟨h25, c26⟩ := c25.moveAt (j := 26) entry 1 20 (by decide) (by decide) rfl rfl
  obtain ⟨h26, c27⟩ := c26.constantAt (j := 27) entry 2 32 (by decide) (by decide) rfl rfl
  obtain ⟨u, called, resumeAt, value, high⟩ := call_compare callee entry true c27 i listed active
    (congrArg (· + 32#64) ready.slot) ready.endpoint rfl
  have test : (u.readReg .W64 .x0 == 0#64) = !(fieldMatches initial i true) := by
    change (u.readReg64 .x0 == 0#64) = _
    rw [value]
    exact zeroTest initial i true
  have first := h24.append (h25.append (h26.append called))
  have slot := (high 21 (by decide) (by decide)).trans ready.slot
  cases equal : fieldMatches initial i true
  · obtain ⟨h28, cursor⟩ := resumeAt.cbzAt (j := 31) entry .W64 0 12 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨u.setPC (sitePC initial.pc 31), ?_, ?_⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using first.append h28
    · exact ⟨cursor, (high 19 (by decide) (by decide)).trans ready.needle,
        (high 20 (by decide) (by decide)).trans ready.endpoint, slot,
        (high 22 (by decide) (by decide)).trans ready.count⟩
  · obtain ⟨h28, c29⟩ := resumeAt.cbzAt (j := 29) entry .W64 0 12 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    obtain ⟨h29, c30⟩ := c29.moveAt (j := 30) entry 0 21 (by decide) (by decide) rfl rfl
    obtain ⟨h30, c35⟩ := c30.jumpAt (j := 35) entry 20 rfl rfl
    let moved := writeAt (u.setPC (sitePC initial.pc 29)) 0 (u.readReg64 (.gpr 21)) (sitePC initial.pc 30)
    refine ⟨moved.setPC (sitePC initial.pc 35), ?_, ?_⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using
        first.append (h28.append (h29.append h30))
    · refine ⟨c35, ?_⟩
      change moved.readReg64 .x0 = _
      exact (write_same _ _ _ _ (by decide)).trans slot

theorem probe {initial s : State} (callee : CheckedCompare) (entry : Entry initial) {i n : Nat}
    (listed : i < slotCount) (ready : LoopState initial s 17 i n) :
    ∃ t, Replay initial.pc (returnPC initial) s
      (probeTrace initial i ++
        if qualifies (request initial) (endpointBytes initial) (slotData initial i) then
          [event initial.pc 29, event initial.pc 30] else []) t ∧
      (if qualifies (request initial) (endpointBytes initial) (slotData initial i) then
        Cursor initial 35 t ∧ t.readReg64 .x0 = slotAddress (table initial) i
       else LoopState initial t 31 i n) := by
  let p := slotAddress (table initial) i
  let marker := initial.mem.read64 (p + 64#64)
  have readable : s.mem.canRead (p + 64#64) 8 = true := by
    rw [ready.cursor.mem]
    exact (marker_spill entry listed).1
  have addr : s.readReg64 (.gpr 21) + 64#64 = p + 64#64 := by rw [ready.slot]
  obtain ⟨h17, c18⟩ := ready.cursor.loadWordAt (j := 18) entry 9 21 64 (p + 64#64)
    (by decide) (by decide) addr readable rfl rfl
  let tested := writeAt s 9 (s.mem.read64 (p + 64#64)) (sitePC initial.pc 18)
  have compared : tested.readReg .W64 (.gpr 9) = marker := by
    change tested.readReg64 (.gpr 9) = marker
    rw [write_same _ _ _ _ (by decide), ready.cursor.mem]
    exact (marker_spill entry listed).2
  by_cases empty : marker = 0#64
  · have inactive : occupied initial.mem p = false := by
      change (marker != 0#64) = false
      simp [empty]
    have test : (tested.readReg .W64 (.gpr 9) == 0#64) = true := by rw [compared, empty]; rfl
    obtain ⟨h18, c31⟩ := c18.cbzAt (j := 31) entry .W64 9 52 true rfl test rfl
    refine ⟨tested.setPC (sitePC initial.pc 31), ?_, ?_⟩
    · simpa [probeTrace, qualifies_eq, p, inactive, event] using h17.append h18
    · simp only [qualifies_eq, ← show p = slotAddress (table initial) i from rfl, inactive, Bool.false_and,
        Bool.false_eq_true, if_false]
      exact ⟨c31, ready.needle, ready.endpoint, ready.slot, ready.count⟩
  · have active : occupied initial.mem p = true := by
      change (marker != 0#64) = true
      simp [empty]
    have test : (tested.readReg .W64 (.gpr 9) == 0#64) = false := by
      rw [compared]
      exact beq_eq_false_iff_ne.mpr empty
    obtain ⟨h18, c19⟩ := c18.cbzAt (j := 19) entry .W64 9 52 false rfl test rfl
    have start : LoopState initial (tested.setPC (sitePC initial.pc 19)) 19 i n :=
      ⟨c19, ready.needle, ready.endpoint, ready.slot, ready.count⟩
    obtain ⟨u, checked, position⟩ := compare_identifier callee entry listed active start
    cases matched : fieldMatches initial i false
    · have no : qualifies (request initial) (endpointBytes initial) (slotData initial i) = false := by
        rw [qualifies_eq, matched]
        simp
      refine ⟨u, ?_, ?_⟩
      · simpa [probeTrace, p, active, matched, no, event, List.append_assoc] using (h17.append h18).append checked
      · simpa [no, matched] using position
    · have yes : qualifies (request initial) (endpointBytes initial) (slotData initial i) =
          fieldMatches initial i true := by
        rw [qualifies_eq, matched]
        change (occupied initial.mem p && true && _) = _
        rw [active]
        rfl
      have now : LoopState initial u 24 i n := by simpa [matched] using position
      obtain ⟨v, closed, result⟩ := compare_endpoint callee entry listed active now
      refine ⟨v, ?_, ?_⟩
      · simpa [probeTrace, p, active, matched, yes, event, List.append_assoc] using
          (h17.append h18).append (checked.append closed)
      · simpa [yes] using result

end Discv5.SessionFind.ARM64
