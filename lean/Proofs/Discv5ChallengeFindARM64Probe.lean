import Proofs.Discv5ChallengeFindARM64Control
import Proofs.Discv5ChallengeFindARM64Call

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 5500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def fieldResult (s : State) (i : Nat) (ep : Bool) : Address :=
  Discv5.Reference.byteEqual (slotBytes s i ep) (inputBytes s ep) 32

def fieldMatches (s : State) (i : Nat) (ep : Bool) : Bool := fieldResult s i ep == 1#64

def idTrace (s : State) (p : Address) : List Access :=
  [event s.pc 28, event s.pc 29, event s.pc 30, event s.pc 31] ++
    compareEvents s.pc (p + 0#64) (needle s) ++ [event s.pc 32]

def endpointTrace (s : State) (p : Address) : List Access :=
  [event s.pc 33, event s.pc 34, event s.pc 35, event s.pc 36] ++
    compareEvents s.pc (p + 32#64) (endpoint s) ++ [event s.pc 37]

private theorem zeroTest (s : State) (i : Nat) (ep : Bool) :
    (fieldResult s i ep == 0#64) = !(fieldMatches s i ep) := by
  unfold fieldMatches fieldResult Discv5.Reference.byteEqual
  split <;> rfl

theorem compare_identifier {initial s : State} (callee : CheckedCompare) (entry : Entry initial)
    {i n : Nat} (listed : i < slotCount)
    (active : occupied initial.mem (slotAddress (table initial) i) = true)
    (ready : LoopState initial s 28 i n) :
    ∃ t, Replay initial.pc (returnPC initial) s (idTrace initial (slotAddress (table initial) i)) t ∧
      LoopState initial t (if fieldMatches initial i false then 33 else 40) i n ∧
      t.mem = s.mem ∧ t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  obtain ⟨h28, c29⟩ := ready.cursor.moveAt (j := 29) entry 0 22 (by decide) (by decide) rfl rfl
  obtain ⟨h29, c30⟩ := c29.moveAt (j := 30) entry 1 19 (by decide) (by decide) rfl rfl
  obtain ⟨h30, c31⟩ := c30.constantAt (j := 31) entry 2 32 (by decide) (by decide) rfl rfl
  obtain ⟨u, called, resumeAt, value, mem, high⟩ := call_compare callee entry false c31 i listed active
    (by change s.readReg64 (.gpr 22) = slotAddress (table initial) i + 0#64; rw [BitVec.add_zero]; exact ready.slot)
    ready.needle rfl
  have keeps (r : BitVec 5) (low : 19 ≤ r.toNat) (hi : r.toNat ≤ 25) :
      u.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (high r (by omega) (fun eq => by rw [eq] at hi; contradiction)).trans
      ((write_other _ 2 r _ _ (fun eq => by rw [eq] at low; contradiction)).trans
      ((write_other _ 1 r _ _ (fun eq => by rw [eq] at low; contradiction)).trans
      (write_other s 0 r _ _ (fun eq => by rw [eq] at low; contradiction))))
  have preserved (j : Site) (c : Cursor initial j (u.setPC (sitePC initial.pc j))) :
      LoopState initial (u.setPC (sitePC initial.pc j)) j i n :=
    ready.transfer c keeps
  have test : (u.readReg .W64 .x0 == 0#64) = !(fieldMatches initial i false) := by
    change (u.readReg64 .x0 == 0#64) = _
    rw [value]
    exact zeroTest initial i false
  have first := h28.append (h29.append (h30.append called))
  cases equal : fieldMatches initial i false
  · obtain ⟨h32, cursor⟩ := resumeAt.cbzAt (j := 40) entry .W64 0 32 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨u.setPC (sitePC initial.pc 40), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using first.append h32
    · exact ⟨preserved _ cursor, mem, keeps 24 (by decide) (by decide)⟩
  · obtain ⟨h32, cursor⟩ := resumeAt.cbzAt (j := 33) entry .W64 0 32 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨u.setPC (sitePC initial.pc 33), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using first.append h32
    · exact ⟨preserved _ cursor, mem, keeps 24 (by decide) (by decide)⟩

theorem compare_endpoint {initial s : State} (callee : CheckedCompare) (entry : Entry initial)
    {i n : Nat} (listed : i < slotCount)
    (active : occupied initial.mem (slotAddress (table initial) i) = true)
    (ready : LoopState initial s 33 i n) :
    ∃ t, Replay initial.pc (returnPC initial) s
      (endpointTrace initial (slotAddress (table initial) i) ++
        if fieldMatches initial i true then [event initial.pc 38, event initial.pc 39] else []) t ∧
      (if fieldMatches initial i true then Cursor initial 58 t ∧
          t.readReg64 .x0 = slotAddress (table initial) i
        else LoopState initial t 40 i n) ∧
      t.mem = s.mem ∧ t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  obtain ⟨h33, c34⟩ := ready.cursor.addAt (j := 34) entry 0 22 32 (by decide) (by decide) rfl rfl
  obtain ⟨h34, c35⟩ := c34.moveAt (j := 35) entry 1 20 (by decide) (by decide) rfl rfl
  obtain ⟨h35, c36⟩ := c35.constantAt (j := 36) entry 2 32 (by decide) (by decide) rfl rfl
  obtain ⟨u, called, resumeAt, value, mem, high⟩ := call_compare callee entry true c36 i listed active
    (congrArg (· + 32#64) ready.slot) ready.endpoint rfl
  have test : (u.readReg .W64 .x0 == 0#64) = !(fieldMatches initial i true) := by
    change (u.readReg64 .x0 == 0#64) = _
    rw [value]
    exact zeroTest initial i true
  have first := h33.append (h34.append (h35.append called))
  have keeps (r : BitVec 5) (low : 19 ≤ r.toNat) (hi : r.toNat ≤ 25) :
      u.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (high r (by omega) (fun eq => by rw [eq] at hi; contradiction)).trans
      ((write_other _ 2 r _ _ (fun eq => by rw [eq] at low; contradiction)).trans
      ((write_other _ 1 r _ _ (fun eq => by rw [eq] at low; contradiction)).trans
      (write_other s 0 r _ _ (fun eq => by rw [eq] at low; contradiction))))
  have slot := (high 22 (by decide) (by decide)).trans ready.slot
  cases equal : fieldMatches initial i true
  · obtain ⟨h37, cursor⟩ := resumeAt.cbzAt (j := 40) entry .W64 0 12 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨u.setPC (sitePC initial.pc 40), ?_, ?_, mem, keeps 24 (by decide) (by decide)⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using first.append h37
    · exact ready.transfer cursor keeps
  · obtain ⟨h37, c38⟩ := resumeAt.cbzAt (j := 38) entry .W64 0 12 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    obtain ⟨h38, c39⟩ := c38.moveAt (j := 39) entry 0 22 (by decide) (by decide) rfl rfl
    obtain ⟨h39, c58⟩ := c39.jumpAt (j := 58) entry 76 rfl rfl
    let moved := writeAt (u.setPC (sitePC initial.pc 38)) 0 (u.readReg64 (.gpr 22)) (sitePC initial.pc 39)
    refine ⟨moved.setPC (sitePC initial.pc 58), ?_, ?_, mem, ?_⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using
        first.append (h37.append (h38.append h39))
    · rw [if_pos rfl]
      refine ⟨c58, ?_⟩
      change moved.readReg64 .x0 = _
      exact (write_same _ _ _ _ (by decide)).trans slot
    · exact (write_other _ 0 24 _ _ (by decide)).trans (keeps 24 (by decide) (by decide))

end Discv5.ChallengeFind.ARM64
