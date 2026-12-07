import Proofs.Discv5IPFitsARM64LoopStart

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compare_carry)

set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

def allows (lim : Address) (used : Nat) : Bool := lim == 0 || decide (used < lim.toNat)

def limitBranchTrace (s : State) (lim : Address) (check cmp branch : Site) : List Access :=
  [event s.pc check] ++ if lim = 0 then [] else [event s.pc cmp, event s.pc branch]

def gatesTrace (s : State) (counts : Counts) : List Access :=
  [event s.pc 56, ⟨sitePC s.pc 57, some (stateBase s + 0x810#64, 8), none⟩] ++
    limitBranchTrace s (policy s).tableLimit 58 59 60 ++
    (if allows (policy s).tableLimit counts.1 then
      [⟨sitePC s.pc 61, some (stateBase s + 0x808#64, 8), none⟩] ++
      limitBranchTrace s (policy s).bucketLimit 62 63 64 ++
      (if allows (policy s).bucketLimit counts.2 then [event s.pc 65] else [])
    else []) ++ finishTrace s

private theorem limit_branch {initial s : State} (entry : Entry initial)
    {check cmp branch yes no : Site} (cursor : Cursor initial check s)
    (usedReg : BitVec 5) (used : Nat) (lim : Address)
    (value : s.readReg64 (.gpr 9) = lim)
    (usage : s.readReg64 (.gpr usedReg) = BitVec.ofNat 64 used)
    (bound : used < 2^64) (skip fail : Address)
    (cbzCode : instructions[check.val]! = .cbz .W64 false (.gpr 9) skip)
    (cmpCode : instructions[cmp.val]! = .addSubShift .W64 .SUBS .xzr (.gpr usedReg) (.gpr 9) .LSL 0)
    (branchCode : instructions[branch.val]! = .bCond .CS fail)
    (skipMatches : BitVec.ofNat 64 (4 * check.val) + skip = BitVec.ofNat 64 (4 * yes.val))
    (cmpMatches : BitVec.ofNat 64 (4 * check.val) + 4#64 = BitVec.ofNat 64 (4 * cmp.val))
    (branchMatches : BitVec.ofNat 64 (4 * cmp.val) + 4#64 = BitVec.ofNat 64 (4 * branch.val))
    (failed : BitVec.ofNat 64 (4 * branch.val) + fail = BitVec.ofNat 64 (4 * no.val))
    (passed : BitVec.ofNat 64 (4 * branch.val) + 4#64 = BitVec.ofNat 64 (4 * yes.val)) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial (if allows lim used then yes else no) t ∧
      (∀ r : Reg, t.readReg64 r = s.readReg64 r) ∧ trace.length ≤ 3 ∧ TraceGranted initial trace ∧ trace = limitBranchTrace initial lim check cmp branch := by
  have oneSafe := TraceGranted.one (plain_granted entry check)
  have allSafe := oneSafe.append ((TraceGranted.one (plain_granted entry cmp)).append
    (TraceGranted.one (plain_granted entry branch)))
  by_cases zero : lim = 0#64
  · have test : (s.readReg .W64 (.gpr 9) == 0#64) = true := by
      change (s.readReg64 (.gpr 9) == 0#64) = true
      rw [value, zero]
      rfl
    obtain ⟨skipRun, done⟩ := cursor.cbzAt (j := yes) entry .W64 9 skip true cbzCode test skipMatches
    have allowed : allows lim used = true := by simp [allows, zero]
    rw [allowed]
    exact ⟨_, _, skipRun, done, fun _ => rfl, by change 1 ≤ 3; decide, oneSafe, by simp [limitBranchTrace, zero, event]⟩
  · have test : (s.readReg .W64 (.gpr 9) == 0#64) = false := by
      change (s.readReg64 (.gpr 9) == 0#64) = false
      rw [value]
      exact beq_eq_false_iff_ne.mpr zero
    obtain ⟨skipRun, cCmp⟩ := cursor.cbzAt (j := cmp) entry .W64 9 skip false cbzCode test cmpMatches
    obtain ⟨cmpRun, cBranch⟩ := cCmp.compareAt (j := branch) entry (.gpr usedReg) (.gpr 9) cmpCode branchMatches
    let u := s.setPC (sitePC initial.pc cmp)
    let v := (u.setPState (Discv5.Model.Closer.ARM64.compareFlags (u.readReg64 (.gpr usedReg))
      (u.readReg64 (.gpr 9)))).setPC (sitePC initial.pc branch)
    have carry : ConditionHolds .CS v.pstate = decide (lim.toNat ≤ used) := by
      change (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 (.gpr usedReg)) (s.readReg64 (.gpr 9))).c = _
      rw [compare_carry, value, usage, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    by_cases enough : used < lim.toNat
    · have notReached : ¬ lim.toNat ≤ used := by omega
      rw [decide_eq_false notReached] at carry
      obtain ⟨finalRun, next⟩ := cBranch.condAt (j := yes) entry .CS fail false branchCode carry passed
      have allowed : allows lim used = true := by simp [allows, enough]
      rw [allowed]
      exact ⟨_, _, skipRun.append (cmpRun.append finalRun), next, fun _ => rfl, by change 3 ≤ 3; decide, allSafe, by simp [limitBranchTrace, zero, event]⟩
    · have reached : lim.toNat ≤ used := by omega
      rw [decide_eq_true reached] at carry
      obtain ⟨finalRun, next⟩ := cBranch.condAt (j := no) entry .CS fail true branchCode carry failed
      have allowed : allows lim used = false := by simp [allows, zero, enough]
      rw [allowed]
      exact ⟨_, _, skipRun.append (cmpRun.append finalRun), next, fun _ => rfl, by change 3 ≤ 3; decide, allSafe, by simp [limitBranchTrace, zero, event]⟩

theorem result_gates {initial s : State} (entry : Entry initial) (cursor : Cursor initial 56 s)
    (args : LoopArgs initial s slots counts) (tableBound : counts.1 ≤ slots) (bucketBound : counts.2 ≤ slots) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧ Restored initial t ∧
      t.readReg64 .x0 = (if within (policy initial) counts then 1 else 0) ∧ trace.length ≤ 17 ∧ TraceGranted initial trace ∧ trace = gatesTrace initial counts := by
  have tFit : counts.1 < 2^64 := by unfold slots at tableBound; omega
  have bFit : counts.2 < 2^64 := by unfold slots at bucketBound; omega
  obtain ⟨zero, c57⟩ := cursor.constantAt (j := 57) entry 0 0 rfl (by decide) rfl rfl
  let u := writeAt s 0 0 (sitePC initial.pc 57)
  have argU : Arguments initial u := args.args.write_scratch 0 _ _ (by decide)
  let p := stateBase initial + 0x810#64
  have grant := policy_load entry c57.mem 8 (by decide)
  have same : stateBase initial + 0x808#64 + BitVec.ofNat 64 8 = p := by rw [BitVec.add_assoc]; rfl
  change u.mem.canRead (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) 8 = true ∧
    u.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) =
      initial.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) at grant
  rw [same] at grant
  obtain ⟨tableRead, c58⟩ := c57.loadWordAt (j := 58) entry 9 27 0x810#64 p rfl (by decide)
    (by change u.readReg64 (.gpr 27) + 0x810#64 = p; rw [argU.base]) grant.1 rfl rfl
  let v := writeAt u 9 (u.mem.read64 p) (sitePC initial.pc 58)
  have lim : v.readReg64 (.gpr 9) = (policy initial).tableLimit :=
    (write_same _ _ _ _ (by decide)).trans grant.2
  have use : v.readReg64 (.gpr 24) = BitVec.ofNat 64 counts.1 := args.tableCount
  obtain ⟨w, tableTrace, tested, atGate, rwRegs, tl, tableSafe, tableEq⟩ :=
    limit_branch (yes := 61) (no := 66) (cmp := 59) (branch := 60) entry c58 24 counts.1
      (policy initial).tableLimit lim use tFit 12 24 rfl rfl rfl rfl rfl rfl rfl rfl
  have first := zero.append (tableRead.append tested)
  have pSafe : ReadGrant initial p 8 := grant_policy_shift (off := 8) (width := 8) entry (by decide)
  have firstSafe := (TraceGranted.one (plain_granted entry 56)).append
    ((TraceGranted.one (caller_read_granted entry 57 pSafe)).append tableSafe)
  have pEq : p = stateBase initial + 0x810#64 := rfl
  cases table : allows (policy initial).tableLimit counts.1 with
  | false =>
    have c66 : Cursor initial 66 w := by simpa only [table, Bool.false_eq_true, if_false] using atGate
    obtain ⟨t, tail, returned, value⟩ := finish entry c66
    have ret : t.readReg64 .x0 = 0 := value.trans ((rwRegs .x0).trans rfl)
    have no : within (policy initial) counts = false := by
      change (allows (policy initial).tableLimit counts.1 && allows (policy initial).bucketLimit counts.2) = false
      rw [table]
      rfl
    refine ⟨t, _, first.append tail, returned, by simpa [no] using ret, ?_, firstSafe.append (finish_granted entry), by simp [gatesTrace, table, tableEq, p, event]⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    have fixed : (finishTrace initial).length = 7 := rfl
    omega
  | true =>
    have c61 : Cursor initial 61 w := by simpa only [table, if_true] using atGate
    let p := stateBase initial + 0x808#64
    have read := policy_load entry c61.mem 0 (by decide)
    change w.mem.canRead (p + 0#64) 8 = true ∧ w.mem.read64 (p + 0#64) =
      initial.mem.read64 (p + 0#64) at read
    rw [BitVec.add_zero] at read
    have base : w.readReg64 (.gpr 27) = stateBase initial := (rwRegs _).trans args.args.base
    obtain ⟨bucketRead, c62⟩ := c61.loadWordAt (j := 62) entry 9 27 0x808#64 p rfl (by decide)
      (by rw [base]) read.1 rfl rfl
    let x := writeAt w 9 (w.mem.read64 p) (sitePC initial.pc 62)
    have lim : x.readReg64 (.gpr 9) = (policy initial).bucketLimit :=
      (write_same _ _ _ _ (by decide)).trans read.2
    have use : x.readReg64 (.gpr 25) = BitVec.ofNat 64 counts.2  := by
      change w.readReg64 (.gpr 25) = _
      exact (rwRegs (.gpr 25)).trans (show v.readReg64 (.gpr 25) = _ from args.bucketCount)
    obtain ⟨y, bucketTrace, tested, last, ryRegs, bl, bucketSafe, bucketEq⟩ :=
      limit_branch (yes := 65) (no := 66) (cmp := 63) (branch := 64) entry c62 25 counts.2
        (policy initial).bucketLimit lim use bFit 12 8 rfl rfl rfl rfl rfl rfl rfl rfl
    have gate := first.append (bucketRead.append tested)
    have pSafe : ReadGrant initial p 8 := by
      simpa only [p, show 0x808#64 + BitVec.ofNat 64 0 = 0x808#64 from rfl] using
        grant_policy_shift (off := 0) (width := 8) entry (by decide)
    have gateSafe := firstSafe.append ((TraceGranted.one (caller_read_granted entry 61 pSafe)).append bucketSafe)
    have inside : within (policy initial) counts = allows (policy initial).bucketLimit counts.2 := by
      change (allows (policy initial).tableLimit counts.1 && allows (policy initial).bucketLimit counts.2) = _
      rw [table]
      rfl
    cases bucket : allows (policy initial).bucketLimit counts.2 with
    | false =>
      have c66 : Cursor initial 66 y := by simpa only [bucket, Bool.false_eq_true, if_false] using last
      obtain ⟨t, tail, returned, value⟩ := finish entry c66
      have ret : t.readReg64 .x0 = 0 := value.trans ((ryRegs .x0).trans ((rwRegs .x0).trans rfl))
      refine ⟨t, _, gate.append tail, returned, by simpa [inside, bucket] using ret, ?_, gateSafe.append (finish_granted entry), by
        simp [gatesTrace, table, tableEq, bucket, bucketEq, pEq, p, event, List.append_assoc]⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      have fixed : (finishTrace initial).length = 7 := rfl
      omega
    | true =>
      have c65 : Cursor initial 65 y := by simpa only [bucket, if_true] using last
      obtain ⟨one, c66⟩ := c65.constantAt (j := 66) entry 0 1 (by decide) (by decide) rfl rfl
      obtain ⟨t, tail, returned, ret⟩ := finish entry c66
      have value : t.readReg64 .x0 = 1 := ret.trans (write_same _ _ _ _ (by decide))
      refine ⟨t, _, gate.append (one.append tail), returned, by simpa [inside, bucket] using value, ?_,
        gateSafe.append ((TraceGranted.one (plain_granted entry 65)).append (finish_granted entry)), by
          simp [gatesTrace, table, tableEq, bucket, bucketEq, pEq, p, event, List.append_assoc]⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      have fixed : (finishTrace initial).length = 7 := rfl
      omega

end Discv5.IPFits.ARM64
