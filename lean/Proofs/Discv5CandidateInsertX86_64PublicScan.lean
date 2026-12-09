import Proofs.Discv5CandidateInsertX86_64Public

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem public_scan_order {a b : Authority} {s t x y : Cpu} {i fuel : Nat}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (left : ScanState s x 24 i) (right : ScanState t y 24 i)
    (remaining : i + fuel = count s) :
    ∃ u v trace, NativeTrace s.rip (continuation s) x trace u ∧
      NativeTrace t.rip (continuation t) y trace v ∧
      ScanState s u 35 (remainingPosition s i fuel) ∧
      ScanState t v 35 (remainingPosition s i fuel) := by
  induction fuel generalizing i x y with
  | zero =>
    obtain ⟨u, guardA, doneA⟩ := scanGuard first left (by omega)
    obtain ⟨v, guardB, doneB⟩ := scanGuard second right (by rw [← pub.countEq]; omega)
    have exhaustedA : ¬i < count s := by omega
    have exhaustedB : ¬i < count t := by rw [← pub.countEq]; exact exhaustedA
    rw [if_neg exhaustedA] at doneA
    rw [if_neg exhaustedB] at doneB
    have guards : scanGuardTrace s = scanGuardTrace t := by simp [scanGuardTrace, pub.pc]
    refine ⟨u, v, scanGuardTrace s, NativeTrace.ofReplay guardA, ?_, ?_, ?_⟩
    · rw [guards]; exact NativeTrace.ofReplay guardB
    · simpa [remainingPosition, List.range'] using doneA
    · simpa [remainingPosition, List.range'] using doneB
  | succ fuel ih =>
    have insideA : i < count s := by omega
    have insideB : i < count t := by rw [← pub.countEq]; exact insideA
    obtain ⟨uA, guardA, gA⟩ := scanGuard first left (by omega)
    obtain ⟨uB, guardB, gB⟩ := scanGuard second right (by rw [← pub.countEq]; omega)
    rw [if_pos insideA] at gA
    rw [if_pos insideB] at gB
    obtain ⟨vA, setupA, readyA⟩ := closerSetup first insideA gA
    obtain ⟨vB, setupB, readyB⟩ := closerSetup second insideB gB
    obtain ⟨callA, _, _, _⟩ := enter_closer first readyA
    obtain ⟨callB, _, _, _⟩ := enter_closer second readyB
    obtain ⟨wA, traceA, closerA, retA, _, eventsA, shapeA, completeA⟩ := closerPost first insideA readyA
    obtain ⟨wB, traceB, closerB, retB, _, eventsB, shapeB, completeB⟩ := closerPost second insideB readyB
    have child := closer_child_trace_public first second pub insideA readyA readyB completeA completeB
    have traceEq : traceA = traceB := by rw [shapeA, shapeB, child]
    have guards : scanGuardTrace s = scanGuardTrace t := by simp [scanGuardTrace, pub.pc]
    have setups : closerSetupTrace s = closerSetupTrace t := by simp [closerSetupTrace, pub.pc]
    have branches : closerBranchTrace s = closerBranchTrace t := by simp [closerBranchTrace, pub.pc]
    have calls : ([⟨sitePC s.rip 30, 5, none, some (Discv5.Bucket.X86_64.spillAddress s 8, 8)⟩] : List Access) =
        [⟨sitePC t.rip 30, 5, none, some (Discv5.Bucket.X86_64.spillAddress t 8, 8)⟩] := by
      rw [pub.pc, public_spill_address pub]
    obtain ⟨zA, branchA, branchedA⟩ := closerBranch first retA
    obtain ⟨zB, branchB, branchedB⟩ := closerBranch second retB
    rw [nearer_test retA] at branchedA
    rw [nearer_test retB, ← public_nearer pub insideA] at branchedB
    cases hit : nearerAt s i with
    | true =>
      simp only [hit, if_true] at branchedA branchedB
      refine ⟨zA, zB, _, (NativeTrace.ofReplay guardA).append ((NativeTrace.ofReplay setupA).append
        ((NativeTrace.ofReplay callA).append (closerA.append (NativeTrace.ofReplay branchA)))), ?_, ?_, ?_⟩
      · rw [guards, setups, calls, traceEq, branches]
        exact (NativeTrace.ofReplay guardB).append ((NativeTrace.ofReplay setupB).append
          ((NativeTrace.ofReplay callB).append (closerB.append (NativeTrace.ofReplay branchB))))
      · simpa [remainingPosition, List.range'_succ, hit] using branchedA
      · simpa [remainingPosition, List.range'_succ, hit] using branchedB
    | false =>
      simp only [hit, Bool.false_eq_true, if_false] at branchedA branchedB
      obtain ⟨nextA, advanceA, moreA⟩ := scanAdvance first branchedA
      obtain ⟨nextB, advanceB, moreB⟩ := scanAdvance second branchedB
      obtain ⟨lastA, lastB, restTrace, restA, restB, doneA, doneB⟩ := ih moreA moreB (by omega)
      have idx : remainingPosition s i (fuel + 1) = remainingPosition s (i + 1) fuel := by
        simp [remainingPosition, List.range'_succ, hit]
        omega
      have advances : scanAdvanceTrace s = scanAdvanceTrace t := by simp [scanAdvanceTrace, pub.pc]
      refine ⟨lastA, lastB, _, (NativeTrace.ofReplay guardA).append ((NativeTrace.ofReplay setupA).append
        ((NativeTrace.ofReplay callA).append (closerA.append ((NativeTrace.ofReplay branchA).append
          ((NativeTrace.ofReplay advanceA).append restA))))), ?_, idx.symm ▸ doneA, idx.symm ▸ doneB⟩
      rw [guards, setups, calls, traceEq, branches, advances]
      exact (NativeTrace.ofReplay guardB).append ((NativeTrace.ofReplay setupB).append
        ((NativeTrace.ofReplay callB).append (closerB.append ((NativeTrace.ofReplay branchB).append
          ((NativeTrace.ofReplay advanceB).append restB)))))

theorem public_scan_from_entry {a b : Authority} {s t : Cpu}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (different : identifier s.mem (localId s) ≠ identifier s.mem (node s))
    (absent : candidateResult s = 0#64) :
    ∃ u v trace, NativeTrace s.rip (continuation s) s trace u ∧
      NativeTrace t.rip (continuation t) t trace v ∧
      ScanState s u 35 (insertionIndex s) ∧ ScanState t v 35 (insertionIndex s) := by
  have different' : identifier t.mem (localId t) ≠ identifier t.mem (node t) := by
    rw [← pub.localId, ← pub.incomingId]; exact different
  obtain ⟨p, prepA, argsA⟩ := prepare first
  obtain ⟨q, prepB, argsB⟩ := prepare second
  obtain ⟨c, setupA, readyA⟩ := equalSetup first argsA
  obtain ⟨d, setupB, readyB⟩ := equalSetup second argsB
  obtain ⟨callA, _, _, _⟩ := enter_equal first readyA
  obtain ⟨callB, _, _, _⟩ := enter_equal second readyB
  obtain ⟨eqA, sitesA, calleeA, postA, _, completeA⟩ := equalPost first readyA
  obtain ⟨eqB, sitesB, calleeB, postB, _, completeB⟩ := equalPost second readyB
  obtain ⟨branchA, branchRunA, splitA⟩ := equalBranch first postA
  obtain ⟨branchB, branchRunB, splitB⟩ := equalBranch second postB
  have unmatchedA : EqualBranched s branchA false := by simpa [different] using splitA
  have unmatchedB : EqualBranched t branchB false := by simpa [different'] using splitB
  obtain ⟨fA, findSetupA, findReadyA⟩ := findSetup first unmatchedA
  obtain ⟨fB, findSetupB, findReadyB⟩ := findSetup second unmatchedB
  obtain ⟨findCallA, _, _, _⟩ := enter_find first findReadyA
  obtain ⟨findCallB, _, _, _⟩ := enter_find second findReadyB
  obtain ⟨zA, traceA, nativeA, foundA, _, findCompleteA⟩ := findPost first findReadyA
  obtain ⟨zB, traceB, nativeB, foundB, _, findCompleteB⟩ := findPost second findReadyB
  have eqFind := find_child_trace_public first second pub findReadyA findReadyB findCompleteA findCompleteB
  have zeroA : zA.regs.rax = 0#64 := by rw [foundA.value, findReference first findReadyA, absent]
  have zeroB : zB.regs.rax = 0#64 := by rw [← eqFind.2, zeroA]
  obtain ⟨vA, findBranchA, splitFindA⟩ := findBranch first foundA
  obtain ⟨vB, findBranchB, splitFindB⟩ := findBranch second foundB
  have unmatchedFindA : FindBranched s vA false := by simpa [zeroA] using splitFindA
  have unmatchedFindB : FindBranched t vB false := by simpa [zeroB] using splitFindB
  obtain ⟨scanA, startA, startStateA⟩ := scanStart first unmatchedFindA
  obtain ⟨scanB, startB, startStateB⟩ := scanStart second unmatchedFindB
  obtain ⟨endA, endB, scanTrace, orderA, orderB, doneA, doneB⟩ :=
    public_scan_order first second pub startStateA startStateB (i := 0) (fuel := count s) (by omega)
  have fixed := public_fixed_traces pub
  have child := equal_child_trace_public first second pub readyA readyB completeA completeB
  have setupFind : findSetupTrace s = findSetupTrace t := by simp [findSetupTrace, pub.pc]
  have branchFind : findBranchTrace s = findBranchTrace t := by simp [findBranchTrace, pub.pc]
  have starts : scanStartTrace s = scanStartTrace t := by simp [scanStartTrace, countAddress, pub.pc, pub.lookupAddress]
  have callEq (i : Site) : ([⟨sitePC s.rip i, 5, none, some (Discv5.Bucket.X86_64.spillAddress s 8, 8)⟩] : List Access) =
      [⟨sitePC t.rip i, 5, none, some (Discv5.Bucket.X86_64.spillAddress t 8, 8)⟩] := by
    rw [pub.pc, public_spill_address pub]
  refine ⟨endA, endB, _, (((NativeTrace.ofReplay (prepA.append setupA)).append
    (NativeTrace.ofReplay callA)).append calleeA).append
      ((NativeTrace.ofReplay (branchRunA.append findSetupA)).append ((NativeTrace.ofReplay findCallA).append
        (nativeA.append ((NativeTrace.ofReplay (findBranchA.append startA)).append orderA)))), ?_, ?_, ?_⟩
  · rw [fixed.1, fixed.2.1, callEq 14, child, fixed.2.2.1, setupFind, callEq 19, eqFind.1, branchFind, starts]
    exact (((NativeTrace.ofReplay (prepB.append setupB)).append
      (NativeTrace.ofReplay callB)).append calleeB).append
        ((NativeTrace.ofReplay (branchRunB.append findSetupB)).append ((NativeTrace.ofReplay findCallB).append
          (nativeB.append ((NativeTrace.ofReplay (findBranchB.append startB)).append orderB))))
  · simpa [insertionIndex, ← position_model] using doneA
  · simpa [insertionIndex, ← position_model] using doneB

theorem full_public_trace {a b : Authority} {s t u v : Cpu} {x y : List Access}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (different : identifier s.mem (localId s) ≠ identifier s.mem (node s))
    (absent : candidateResult s = 0#64) (full : capacity ≤ insertionIndex s)
    (runA : NativeTrace s.rip (continuation s) s x u) (doneA : u.rip = continuation s)
    (runB : NativeTrace t.rip (continuation t) t y v) (doneB : v.rip = continuation t) : x = y := by
  obtain ⟨scanA, scanB, prefixTrace, pathA, pathB, stateA, stateB⟩ :=
    public_scan_from_entry first second pub different absent
  have bound : insertionIndex s ≤ capacity := position_limit first
  obtain ⟨guardedA, guardA, edgeA⟩ := capacityGuard first stateA bound
  obtain ⟨guardedB, guardB, edgeB⟩ := capacityGuard second stateB bound
  have noRoom : ¬insertionIndex s < capacity := by omega
  rw [if_neg noRoom] at edgeA edgeB
  obtain ⟨endA, tailA, abiA, _, _, _⟩ := reject first
    ⟨edgeA.cursor, edgeA.stackPtr, edgeA.scratchReg, edgeA.lookupReg, edgeA.nodeReg⟩
  obtain ⟨endB, tailB, abiB, _, _, _⟩ := reject second
    ⟨edgeB.cursor, edgeB.stackPtr, edgeB.scratchReg, edgeB.lookupReg, edgeB.nodeReg⟩
  obtain ⟨_, equalA⟩ := runA.unique (pathA.append ((NativeTrace.ofReplay guardA).append tailA)) doneA abiA.1
  obtain ⟨_, equalB⟩ := runB.unique (pathB.append ((NativeTrace.ofReplay guardB).append tailB)) doneB abiB.1
  rw [equalA, equalB, (public_fixed_traces pub).2.2.2]
  simp [capacityTrace, pub.pc]

#print axioms Discv5.CandidateInsert.X86_64.full_public_trace
#print axioms Discv5.CandidateInsert.X86_64.public_scan_from_entry
#print axioms Discv5.CandidateInsert.X86_64.public_scan_order
end Discv5.CandidateInsert.X86_64
