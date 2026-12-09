import Proofs.Discv5IPFitsX86_64PublicDecision

namespace Discv5.IPFits.X86_64
open X86
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem slotFold_public {a b : Cpu} (same : PublicEq a b) (offset : Nat) (counts : Counts) :
    slotFold a offset counts = slotFold b offset counts := by
  have items : slotList a = slotList b := by
    unfold slotList
    exact congrArg List.ofFn (funext fun i => same.slots i i.isLt)
  unfold slotFold
  rw [same.policy, same.candidate, same.bucket, same.excluded, items]

theorem enabled_paired {ga gb : Grants} {a b sa sb : Cpu}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ca : Cursor a 16 sa) (cb : Cursor b 16 sb) (argsA : Arguments a sa) (argsB : Arguments b sb)
    (stateA : sa.regs.rax = stateBase a) (stateB : sb.regs.rax = stateBase b)
    (dfA : sa.flags.df = false) (dfB : sb.flags.df = false) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      ta.rip = returnPC a ∧ tb.rip = returnPC b := by
  obtain ⟨ua, ub, candidateTrace, candA, candB, gateA, gateB, argA, argB, clearA, clearB⟩ :=
    candidateLAN_paired ea eb same ca cb argsA argsB stateA stateB
  have bypassEq : bypassLAN a = bypassLAN b := by simp [bypassLAN, same.policy, same.candidate]
  cases bypass : bypassLAN a with
  | true =>
    have bypassB : bypassLAN b = true := by rw [← bypassEq]; exact bypass
    have a72 : Cursor a 72 ua := by simpa [bypass] using gateA
    have b72 : Cursor b 72 ub := by simpa [bypassB] using gateB
    obtain ⟨ta, finishA, pcA⟩ := accept_exact ea a72
    obtain ⟨tb, finishB, pcB⟩ := accept_exact eb b72
    have finishEq : (⟨sitePC a.rip 72, 5, none, none⟩ :: finishObservations a) =
        (⟨sitePC b.rip 72, 5, none, none⟩ :: finishObservations b) := by
      rw [same.pc, finishObservations_public same]
    refine ⟨ta, tb, candidateTrace ++ (⟨sitePC a.rip 72, 5, none, none⟩ :: finishObservations a),
      candA.append finishA, ?_, pcA, pcB⟩
    rw [finishEq]; exact candB.append finishB
  | false =>
    have bypassB : bypassLAN b = false := by rw [← bypassEq]; exact bypass
    have a22 : Cursor a 22 ua := by simpa [bypass] using gateA
    have b22 : Cursor b 22 ub := by simpa [bypassB] using gateB
    obtain ⟨va, setupA, a32, startA, dfVA⟩ := begin_scan_exact ea a22 argA
    obtain ⟨vb, setupB, b32, startB, dfVB⟩ := begin_scan_exact eb b22 argB
    obtain ⟨wa, wb, scanTrace, scanA, scanB, a60, b60, argsWA, argsWB, _, _⟩ :=
      scan_loop_paired ea eb same (slots - 1) (by decide : 0 < slots) (by decide)
        a32 b32 startA.loop startB.loop (dfVA.trans (clearA.trans dfA)) (dfVB.trans (clearB.trans dfB))
    have countsEq := slotFold_public same 0 (0, 0)
    have bound := foldl_bounds (policy a) (candidate a) a.regs.rdx a.regs.rcx (slotList a) (0, 0) (by decide)
    have firstBound : (slotFold a 0 (0, 0)).1 ≤ slots := by
      have h := bound.1
      simpa [slotFold, slotList] using h
    have secondBound : (slotFold a 0 (0, 0)).2 ≤ slots := by
      have h := bound.2
      exact Nat.le_trans (by simpa [slotFold, slotList] using h) firstBound
    have tFit : (slotFold a 0 (0, 0)).1 < 2^64 := by unfold slots at firstBound; omega
    have bFit : (slotFold a 0 (0, 0)).2 < 2^64 := by unfold slots at secondBound; omega
    have tFitB : (slotFold b 0 (0, 0)).1 < 2^64 := by rw [← countsEq]; exact tFit
    have bFitB : (slotFold b 0 (0, 0)).2 < 2^64 := by rw [← countsEq]; exact bFit
    obtain ⟨ta, finishA, pcA⟩ := result_gates_exact ea a60 argsWA tFit bFit
    obtain ⟨tb, finishB, pcB⟩ := result_gates_exact eb b60 argsWB tFitB bFitB
    have resultEq : resultObservations a (slotFold a 0 (0, 0)) = resultObservations b (slotFold b 0 (0, 0)) := by
      rw [countsEq, resultObservations_public same]
    refine ⟨ta, tb, ((candidateTrace ++ scanStartObservations a) ++ scanTrace) ++ resultObservations a (slotFold a 0 (0, 0)),
      ((candA.append setupA).append scanA).append finishA, ?_, pcA, pcB⟩
    rw [scanStartObservations_public same, resultEq]
    exact ((candB.append setupB).append scanB).append finishB

theorem completed_public_trace {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Access}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ra : Completed a af ta) (rb : Completed b bf tb) : ta = tb := by
  cases disabled : limitsDisabled a with
  | true => exact disabled_public_trace ea eb same ra rb disabled
  | false =>
    have disabledB : limitsDisabled b = false := by simpa only [limitsDisabled, ← same.policy] using disabled
    obtain ⟨sa, prepA, atA, argsA, stateA, clearA⟩ := prepare_exact ea
    obtain ⟨sb, prepB, atB, argsB, stateB, clearB⟩ := prepare_exact eb
    obtain ⟨ua, limitA, gateA, argA, valueA, dfA⟩ := limits_exact ea atA argsA stateA
    obtain ⟨ub, limitB, gateB, argB, valueB, dfB⟩ := limits_exact eb atB argsB stateB
    have a16 : Cursor a 16 ua := by simpa [disabled] using gateA
    have b16 : Cursor b 16 ub := by simpa [disabledB] using gateB
    obtain ⟨fa, fb, trace, runA, runB, pcA, pcB⟩ :=
      enabled_paired ea eb same a16 b16 argA argB valueA valueB (dfA.trans (clearA.trans ea.directionClear))
        (dfB.trans (clearB.trans eb.directionClear))
    have prefixEq : prepareObservations a ++ limitsObservations a = prepareObservations b ++ limitsObservations b := by
      rw [prepareObservations_public same, limitsObservations_public same]
    have actualA := (ra.1.unique ra.2 ((prepA.append limitA).append runA) pcA).2
    have actualB := (rb.1.unique rb.2 ((prepB.append limitB).append runB) pcB).2
    rw [actualA, actualB, prefixEq]

end Discv5.IPFits.X86_64
