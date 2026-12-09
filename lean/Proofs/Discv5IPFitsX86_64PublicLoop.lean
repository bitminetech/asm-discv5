import Proofs.Discv5IPFitsX86_64PublicLAN

namespace Discv5.IPFits.X86_64
open X86
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem eligible_public {a b : Cpu} (same : PublicEq a b) {i : Nat} (listed : i < slots) :
    eligible a i = eligible b i := by
  have geometry : slotBase a i = slotBase b i := by simp [slotBase, tableBase, same.stateBase]
  simp only [eligible, geometry, same.slots i listed, same.excluded, same.candidate]

theorem prefixMatches_public {a b : Cpu} (same : PublicEq a b) {i : Nat} (listed : i < slots) :
    prefixMatches a i = prefixMatches b i := by
  simp only [prefixMatches, same.slots i listed, same.candidate, same.policy]

theorem slotMatches_public {a b : Cpu} (same : PublicEq a b) {i : Nat} (listed : i < slots) :
    slotMatches (policy a) (candidate a) a.regs.rcx (slot a i) =
      slotMatches (policy b) (candidate b) b.regs.rcx (slot b i) := by
  rw [same.policy, same.candidate, same.excluded, same.slots i listed]

theorem slot_matches_gate_paired {ga gb : Grants} {a b sa sb : Cpu} {i : Nat} {countsA countsB : Counts}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b) (listed : i < slots)
    (ca : Cursor a 32 sa) (cb : Cursor b 32 sb)
    (argsA : LoopArgs a sa i countsA) (argsB : LoopArgs b sb i countsB)
    (dfA : sa.flags.df = false) (dfB : sb.flags.df = false) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a (if slotMatches (policy a) (candidate a) a.regs.rcx (slot a i) then 52 else 57) ta ∧
      Cursor b (if slotMatches (policy b) (candidate b) b.regs.rcx (slot b i) then 52 else 57) tb ∧
      LoopArgs a ta i countsA ∧ LoopArgs b tb i countsB ∧ ta.flags.df = false ∧ tb.flags.df = false := by
  have decompA : slotMatches (policy a) (candidate a) a.regs.rcx (slot a i) =
      (eligible a i && prefixMatches a i && ((policy a).limitLAN || !(slot a i).endpoint.isLAN)) := rfl
  have decompB : slotMatches (policy b) (candidate b) b.regs.rcx (slot b i) =
      (eligible b i && prefixMatches b i && ((policy b).limitLAN || !(slot b i).endpoint.isLAN)) := rfl
  obtain ⟨ua, gateA, atA, argA, clearA⟩ := slot_gate_exact ea ca listed argsA
  obtain ⟨ub, gateB, atB, argB, clearB⟩ := slot_gate_exact eb cb listed argsB
  have sameGate := gateObservations_public same listed
  cases eligibleA : eligible a i with
  | false =>
    have eligibleB : eligible b i = false := by rw [← eligible_public same listed]; exact eligibleA
    have a57 : Cursor a 57 ua := by simpa [eligibleA] using atA
    have b57 : Cursor b 57 ub := by simpa [eligibleB] using atB
    refine ⟨ua, ub, gateObservations a i, gateA, ?_, ?_, ?_, argA, argB, clearA.trans dfA, clearB.trans dfB⟩
    · rw [sameGate]; exact gateB
    · simpa [decompA, eligibleA] using a57
    · simpa [decompB, eligibleB] using b57
  | true =>
    have eligibleB : eligible b i = true := by rw [← eligible_public same listed]; exact eligibleA
    have a39 : Cursor a 39 ua := by simpa [eligibleA] using atA
    have b39 : Cursor b 39 ub := by simpa [eligibleB] using atB
    have familyA : (slot a i).endpoint.family = (candidate a).family := by
      have h := eligibleA
      simp only [eligible, Bool.and_eq_true] at h
      exact beq_iff_eq.mp h.2
    have familyB : (slot b i).endpoint.family = (candidate b).family := by
      have h := eligibleB
      simp only [eligible, Bool.and_eq_true] at h
      exact beq_iff_eq.mp h.2
    obtain ⟨va, vb, prefixTrace, preA, preB, aPrefix, bPrefix, argsVA, argsVB, dfVA, dfVB⟩ :=
      prefix_gate_paired ea eb same listed a39 b39 argA argB (clearA.trans dfA) (clearB.trans dfB)
    cases prefixA : prefixMatches a i with
    | false =>
      have prefixB : prefixMatches b i = false := by rw [← prefixMatches_public same listed]; exact prefixA
      have a57 : Cursor a 57 va := by simpa [prefixA] using aPrefix
      have b57 : Cursor b 57 vb := by simpa [prefixB] using bPrefix
      refine ⟨va, vb, gateObservations a i ++ prefixTrace, gateA.append preA, ?_, ?_, ?_, argsVA, argsVB, dfVA, dfVB⟩
      · rw [sameGate]; exact gateB.append preB
      · simpa [decompA, eligibleA, prefixA] using a57
      · simpa [decompB, eligibleB, prefixB] using b57
    | true =>
      have prefixB : prefixMatches b i = true := by rw [← prefixMatches_public same listed]; exact prefixA
      have a45 : Cursor a 45 va := by simpa [prefixA] using aPrefix
      have b45 : Cursor b 45 vb := by simpa [prefixB] using bPrefix
      obtain ⟨ta, tb, lanTrace, lanA, lanB, nextA, nextB, argsTA, argsTB, clearTA, clearTB⟩ :=
        slotLAN_gate_paired ea eb same listed a45 b45 argsVA argsVB familyA familyB
      refine ⟨ta, tb, (gateObservations a i ++ prefixTrace) ++ lanTrace,
        (gateA.append preA).append lanA, ?_, ?_, ?_, argsTA, argsTB, clearTA.trans dfVA, clearTB.trans dfVB⟩
      · rw [sameGate]; exact (gateB.append preB).append lanB
      · simpa [decompA, eligibleA, prefixA] using nextA
      · simpa [decompB, eligibleB, prefixB] using nextB

theorem slot_round_paired {ga gb : Grants} {a b sa sb : Cpu} {i : Nat} {countsA countsB : Counts}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b) (listed : i < slots)
    (ca : Cursor a 32 sa) (cb : Cursor b 32 sb)
    (argsA : LoopArgs a sa i countsA) (argsB : LoopArgs b sb i countsB)
    (dfA : sa.flags.df = false) (dfB : sb.flags.df = false) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a (if i + 1 < slots then 32 else 60) ta ∧
      Cursor b (if i + 1 < slots then 32 else 60) tb ∧
      LoopArgs a ta (i + 1) (nextCounts a i countsA) ∧
      LoopArgs b tb (i + 1) (nextCounts b i countsB) ∧ ta.flags.df = false ∧ tb.flags.df = false := by
  obtain ⟨ua, ub, gateTrace, gateA, gateB, atA, atB, argA, argB, clearA, clearB⟩ :=
    slot_matches_gate_paired ea eb same listed ca cb argsA argsB dfA dfB
  have sameAdvance : advanceObservations a = advanceObservations b := by simp [advanceObservations, same.pc]
  cases matchedA : slotMatches (policy a) (candidate a) a.regs.rcx (slot a i) with
  | false =>
    have matchedB : slotMatches (policy b) (candidate b) b.regs.rcx (slot b i) = false := by
      rw [← slotMatches_public same listed]; exact matchedA
    have a57 : Cursor a 57 ua := by simpa [matchedA] using atA
    have b57 : Cursor b 57 ub := by simpa [matchedB] using atB
    obtain ⟨ta, advanceA, nextA, argsTA, dfTA⟩ := advance_slot_exact ea a57 listed argA
    obtain ⟨tb, advanceB, nextB, argsTB, dfTB⟩ := advance_slot_exact eb b57 listed argB
    refine ⟨ta, tb, gateTrace ++ advanceObservations a, gateA.append advanceA, ?_, nextA, nextB, ?_, ?_,
      dfTA.trans clearA, dfTB.trans clearB⟩
    · rw [sameAdvance]; exact gateB.append advanceB
    · simpa [nextCounts, countSlot, matchedA] using argsTA
    · simpa [nextCounts, countSlot, matchedB] using argsTB
  | true =>
    have matchedB : slotMatches (policy b) (candidate b) b.regs.rcx (slot b i) = true := by
      rw [← slotMatches_public same listed]; exact matchedA
    have a52 : Cursor a 52 ua := by simpa [matchedA] using atA
    have b52 : Cursor b 52 ub := by simpa [matchedB] using atB
    obtain ⟨va, countA, a57, argsVA, dfVA⟩ := count_matching_slot_exact ea a52 listed argA
    obtain ⟨vb, countB, b57, argsVB, dfVB⟩ := count_matching_slot_exact eb b52 listed argB
    obtain ⟨ta, advanceA, nextA, argsTA, dfTA⟩ := advance_slot_exact ea a57 listed argsVA
    obtain ⟨tb, advanceB, nextB, argsTB, dfTB⟩ := advance_slot_exact eb b57 listed argsVB
    have sameCount := countObservations_public same listed
    refine ⟨ta, tb, (gateTrace ++ countObservations a i) ++ advanceObservations a,
      (gateA.append countA).append advanceA, ?_, nextA, nextB, ?_, ?_,
      dfTA.trans (dfVA.trans clearA), dfTB.trans (dfVB.trans clearB)⟩
    · rw [sameCount, sameAdvance]; exact (gateB.append countB).append advanceB
    · simpa [nextCounts, countSlot, matchedA] using argsTA
    · simpa [nextCounts, countSlot, matchedB] using argsTB

theorem scan_loop_paired {ga gb : Grants} {a b : Cpu} (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (remaining : Nat) {sa sb : Cpu} {i : Nat} {countsA countsB : Counts}
    (listed : i < slots) (fuel : remaining + i + 1 = slots)
    (ca : Cursor a 32 sa) (cb : Cursor b 32 sb)
    (argsA : LoopArgs a sa i countsA) (argsB : LoopArgs b sb i countsB)
    (dfA : sa.flags.df = false) (dfB : sb.flags.df = false) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a 60 ta ∧ Cursor b 60 tb ∧
      LoopArgs a ta slots (slotFold a i countsA) ∧ LoopArgs b tb slots (slotFold b i countsB) ∧
      ta.flags.df = false ∧ tb.flags.df = false := by
  induction remaining generalizing i sa sb countsA countsB with
  | zero =>
    obtain ⟨ta, tb, trace, runA, runB, nextA, nextB, argsTA, argsTB, clearA, clearB⟩ :=
      slot_round_paired ea eb same listed ca cb argsA argsB dfA dfB
    have exit : ¬ i + 1 < slots := by omega
    have finished : i + 1 = slots := by omega
    have ca60 : Cursor a 60 ta := by simpa only [if_neg exit] using nextA
    have cb60 : Cursor b 60 tb := by simpa only [if_neg exit] using nextB
    have argsTA := finished ▸ argsTA
    have argsTB := finished ▸ argsTB
    rw [slotFold_step a i listed, finished, slotFold_done, slotFold_step b i listed, finished, slotFold_done]
    exact ⟨ta, tb, trace, runA, runB, ca60, cb60, argsTA, argsTB, clearA, clearB⟩
  | succ n ih =>
    obtain ⟨ua, ub, first, runA, runB, nextA, nextB, argsUA, argsUB, clearA, clearB⟩ :=
      slot_round_paired ea eb same listed ca cb argsA argsB dfA dfB
    have enough : i + 1 < slots := by omega
    have nextFuel : n + (i + 1) + 1 = slots := by omega
    have ca32 : Cursor a 32 ua := by simpa only [if_pos enough] using nextA
    have cb32 : Cursor b 32 ub := by simpa only [if_pos enough] using nextB
    obtain ⟨ta, tb, rest, tailA, tailB, ca60, cb60, argsTA, argsTB, dfTA, dfTB⟩ :=
      ih enough nextFuel ca32 cb32 argsUA argsUB clearA clearB
    rw [slotFold_step a i listed, slotFold_step b i listed]
    exact ⟨ta, tb, first ++ rest, runA.append tailA, runB.append tailB,
      ca60, cb60, argsTA, argsTB, dfTA, dfTB⟩

end Discv5.IPFits.X86_64
