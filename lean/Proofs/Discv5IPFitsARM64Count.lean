import Proofs.Discv5IPFitsARM64SlotLAN
import Proofs.Discv5IPFitsARM64Advance

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

def inBucket (s : State) (i : Nat) : Bool :=
  (slot s i).bucket.zeroExtend 64 == s.readReg64 .x2

def countTrace (s : State) (i : Nat) : List Access :=
  [event s.pc 48, ⟨sitePC s.pc 49, some (slotBase s i + 0x69#64, 1), none⟩,
    event s.pc 50, event s.pc 51] ++ if inBucket s i then [event s.pc 52] else []

noncomputable def slotRoundTrace (s : State) (i : Nat) : List Access :=
  slotGateTrace s i ++ (if eligible s i then
    slotPrefixTrace s i ++ (if matchesPrefix s i then
      slotLANGateTrace s i ++ (if countsLAN s i then countTrace s i else [])
    else [])
  else []) ++ advanceTrace s

theorem count_slot {initial s : State} (entry : Entry initial) (cursor : Cursor initial 48 s)
    {i : Nat} {counts : Counts} (listed : i < slots) (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial 53 t ∧ LoopArgs initial t i
        (counts.1 + 1, counts.2 + (if inBucket initial i then 1 else 0)) ∧ trace.length ≤ 5 ∧ TraceGranted initial trace ∧ trace = countTrace initial i := by
  let base := initial.pc
  obtain ⟨add, c49⟩ := cursor.addAt (j := 49) entry 24 24 1 rfl (by decide) rfl rfl
  let u := writeAt s 24 (s.readReg64 (.gpr 24) + 1) (sitePC base 49)
  let p := slotBase initial i + 0x69#64
  have addr : u.readReg64 (.gpr 22) + 0x69#64 = p := by
    change s.readReg64 (.gpr 22) + 0x69#64 = p
    rw [args.pointer]
  have grant : u.mem.canRead p 1 = true := by
    change s.mem.canRead p 1 = true
    rw [cursor.mem]
    exact slot_read entry listed (off := 105) (width := 1) (by decide)
  obtain ⟨load, c50⟩ := c49.loadByteAt (j := 50) entry 9 22 0x69#64 p rfl (by decide) addr grant rfl rfl
  let v := writeAt u 9 (u.mem.read8 p |>.zeroExtend 64) (sitePC base 50)
  obtain ⟨compare, c51⟩ := c50.compareAt (j := 51) entry (.gpr 9) (.gpr 20) rfl rfl
  let w := (v.setPState (compareFlags (v.readReg64 (.gpr 9)) (v.readReg64 (.gpr 20)))).setPC (sitePC base 51)
  have reg : v.readReg64 (.gpr 9) = (slot initial i).bucket.zeroExtend 64 := by
    change (s.mem.read8 p).zeroExtend 64 = _
    rw [cursor.mem]
    exact congrArg (fun a : BitVec 8 => a.zeroExtend 64) (slot_tag entry listed (off := 105) (by decide))
  have test : ConditionHolds .NE w.pstate = !(inBucket initial i) := by
    change (!(compareFlags (v.readReg64 (.gpr 9)) (s.readReg64 (.gpr 20))).z) = _
    rw [compare_zero, reg, args.args.bucket]
    rfl
  have argU : Arguments initial u := args.args.write_other 24 _ _ (by decide) (by decide) (by decide) (by decide)
  have argV : Arguments initial v := argU.write_scratch 9 _ _ (by decide)
  have table : v.readReg64 (.gpr 24) = BitVec.ofNat 64 (counts.1 + 1) := by
    change s.readReg64 (.gpr 24) + 1 = _
    rw [args.tableCount, BitVec.ofNat_add]
    rfl
  let before := add.append (load.append compare)
  have readSafe : ReadGrant initial p 1 := grant_slot (off := 105) (width := 1) entry listed (by decide)
  have safe := (TraceGranted.plain entry 48).append
    ((TraceGranted.one (caller_read_granted entry 49 readSafe)).append
      ((TraceGranted.plain entry 50).append (TraceGranted.plain entry 51)))
  cases same : inBucket initial i with
  | false =>
    have take : ConditionHolds .NE w.pstate = true := by rw [test, same]; rfl
    obtain ⟨skip, at53⟩ := c51.condAt (j := 53) entry .NE 8 true rfl take rfl
    exact ⟨_, _, before.append skip, at53, ⟨⟨argV.candidate, argV.bucket, argV.excluded, argV.base⟩, args.pointer, args.count, table, args.bucketCount, args.bits⟩,
      by change 4 ≤ 5; decide, safe, by simp [countTrace, same, event, p]⟩
  | true =>
    have take : ConditionHolds .NE w.pstate = false := by rw [test, same]; rfl
    obtain ⟨branch, c52⟩ := c51.condAt (j := 52) entry .NE 8 false rfl take rfl
    let x := w.setPC (sitePC base 52)
    obtain ⟨inc, c53⟩ := c52.addAt (j := 53) entry 25 25 1 rfl (by decide) rfl rfl
    have at52 : Arguments initial x := ⟨argV.candidate, argV.bucket, argV.excluded, argV.base⟩
    refine ⟨_, _, before.append (branch.append inc), c53,
      ⟨at52.write_other 25 _ _ (by decide) (by decide) (by decide) (by decide),
        args.pointer, args.count, table, ?_, args.bits⟩, by change 5 ≤ 5; decide, safe.append (TraceGranted.plain entry 52), by simp [countTrace, same, event, p]⟩
    change s.readReg64 (.gpr 25) + 1 = _
    rw [args.bucketCount, BitVec.ofNat_add]
    rfl

def nextCounts (s : State) (i : Nat) (counts : Counts) : Counts :=
  countSlot (policy s) (candidate s) (s.readReg64 .x2) (s.readReg64 .x3) counts (slot s i)

theorem match_factors (s : State) (i : Nat) :
    slotMatches (policy s) (candidate s) (s.readReg64 .x3) (slot s i) =
      (eligible s i && matchesPrefix s i && countsLAN s i) := rfl

theorem slot_round {initial s : State} (lan : LANCall.Checked) (pre : CheckedPrefix) (entry : Entry initial)
    (start : Cursor initial 30 s) {i : Nat} {counts : Counts} (listed : i < slots) (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial (if i + 1 < slots then 30 else 56) t ∧ LoopArgs initial t (i + 1) (nextCounts initial i counts) ∧
      trace.length ≤ 204 ∧ TraceGranted initial trace ∧ trace = slotRoundTrace initial i := by
  obtain ⟨u, head, tested, atGate, argsU, headBound, headSafe, headEq⟩ := slot_gate entry start listed args
  by_cases worth : eligible initial i = true
  · have c38 : Cursor initial 38 u := by simpa only [worth, if_true] using atGate
    obtain ⟨v, mid, prefixDone, prefixGate, argsV, midBound, midSafe, midEq⟩ := slot_prefix_check pre entry c38 listed argsU
    by_cases prefixMatch : matchesPrefix initial i = true
    · have c43 : Cursor initial 43 v := by simpa only [prefixMatch, if_true] using prefixGate
      obtain ⟨w, tail, lanDone, lanGate, argsW, tailBound, tailSafe, tailEq⟩ := slot_lan_gate lan entry c43 listed argsV worth
      by_cases counted : countsLAN initial i = true
      · have c48 : Cursor initial 48 w := by simpa only [counted, if_true] using lanGate
        obtain ⟨x, cnt, increment, c53, argsX, cntBound, cntSafe, cntEq⟩ := count_slot entry c48 listed argsW
        obtain ⟨t, steps, next, final, argsT, len, nextSafe, nextEqTrace⟩ := advance_slot entry c53 argsX listed
        have nextEq : nextCounts initial i counts = (counts.1 + 1, counts.2 + (if inBucket initial i then 1 else 0)) := by
          unfold nextCounts countSlot
          rw [match_factors, worth, prefixMatch, counted]
          rfl
        refine ⟨t, _, tested.append (prefixDone.append (lanDone.append (increment.append next))), final,
          nextEq.symm ▸ argsT, ?_,
          headSafe.append (midSafe.append (tailSafe.append (cntSafe.append nextSafe))),
          by simp [slotRoundTrace, worth, prefixMatch, counted, headEq, midEq, tailEq, cntEq, nextEqTrace, List.append_assoc]⟩
        simp only [List.length_append]
        omega
      · have c53 : Cursor initial 53 w := by simpa only [counted, Bool.false_eq_true, if_false] using lanGate
        obtain ⟨t, steps, next, final, argsT, len, nextSafe, nextEqTrace⟩ := advance_slot entry c53 argsW listed
        have remain : nextCounts initial i counts = counts := by
          simp only [nextCounts, countSlot, match_factors, worth, prefixMatch, counted, Bool.true_and, Bool.false_eq_true, if_false]
        refine ⟨t, _, tested.append (prefixDone.append (lanDone.append next)), final, remain.symm ▸ argsT, ?_, headSafe.append (midSafe.append (tailSafe.append nextSafe)),
          by simp [slotRoundTrace, worth, prefixMatch, counted, headEq, midEq, tailEq, nextEqTrace, List.append_assoc]⟩
        simp only [List.length_append]
        omega
    · have c53 : Cursor initial 53 v := by simpa only [prefixMatch, Bool.false_eq_true, if_false] using prefixGate
      obtain ⟨t, steps, next, final, argsT, len, nextSafe, nextEqTrace⟩ := advance_slot entry c53 argsV listed
      have remain : nextCounts initial i counts = counts := by
        simp only [nextCounts, countSlot, match_factors, worth, prefixMatch, Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false]
      refine ⟨t, _, tested.append (prefixDone.append next), final, remain.symm ▸ argsT, ?_, headSafe.append (midSafe.append nextSafe),
        by simp [slotRoundTrace, worth, prefixMatch, headEq, midEq, nextEqTrace, List.append_assoc]⟩
      simp only [List.length_append]
      omega
  · have exit : Cursor initial 53 u := by simpa only [worth, Bool.false_eq_true, if_false] using atGate
    obtain ⟨t, steps, next, final, argsT, len, nextSafe, nextEqTrace⟩ := advance_slot entry exit argsU listed
    have remain : nextCounts initial i counts = counts := by
      have inactive : eligible initial i = false := Bool.eq_false_iff.mpr worth
      simp only [nextCounts, countSlot, match_factors, inactive, Bool.false_and, Bool.false_eq_true, if_false]
    refine ⟨t, _, tested.append next, final, remain.symm ▸ argsT, ?_, headSafe.append nextSafe,
      by simp [slotRoundTrace, worth, headEq, nextEqTrace]⟩
    simp only [List.length_append]
    omega

end Discv5.IPFits.ARM64
