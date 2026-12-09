import Proofs.Discv5IPFitsX86_64SlotLANGrants
import Proofs.Discv5IPFitsX86_64CountGrants

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem slot_round_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (direction : s.flags.df = false) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if i + 1 < slots then 32 else 60) t ∧
      LoopArgs initial t (i + 1) (nextCounts initial i counts) ∧
      t.flags.df = false ∧ trace.length ≤ 236 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨a, first, ran, gate, argsA, dfA, bound, grantA⟩ := slot_matches_gate_granted entry cursor listed args direction
  cases matched : slotMatches (policy initial) (candidate initial) initial.regs.rcx (slot initial i) with
  | false =>
    have c57 : Cursor initial 57 a := by simpa [matched] using gate
    obtain ⟨t, tail, done, next, argsT, dfT, len, grantT⟩ := advance_slot_granted entry c57 listed argsA
    refine ⟨t, first ++ tail, ran.append done, next, ?_, dfT.trans dfA, ?_, ?_⟩
    · simpa [nextCounts, countSlot, matched] using argsT
    · simp only [List.length_append, len]; omega
    · intro e seen
      rcases List.mem_append.mp seen with h | h
      · exact grantA e h
      · exact grantT e h
  | true =>
    have c52 : Cursor initial 52 a := by simpa [matched] using gate
    obtain ⟨b, mid, counted, c57, argsB, dfB, lenB, grantB⟩ := count_matching_slot_granted entry c52 listed argsA
    obtain ⟨t, tail, done, next, argsT, dfT, len, grantT⟩ := advance_slot_granted entry c57 listed argsB
    refine ⟨t, first ++ mid ++ tail, (ran.append counted).append done, next, ?_, dfT.trans (dfB.trans dfA), ?_, ?_⟩
    · simpa [nextCounts, countSlot, matched] using argsT
    · simp only [List.length_append, len]; omega
    · intro e seen
      simp only [List.mem_append, or_assoc] at seen
      rcases seen with h | h | h
      · exact grantA e h
      · exact grantB e h
      · exact grantT e h

theorem scan_loop_granted {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (remaining : Nat) {s : Cpu} {i : Nat} {counts : Counts}
    (listed : i < slots) (fuel : remaining + i + 1 = slots)
    (cursor : Cursor initial 32 s) (args : LoopArgs initial s i counts) (direction : s.flags.df = false) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 60 t ∧ LoopArgs initial t slots (slotFold initial i counts) ∧
      t.flags.df = false ∧ trace.length ≤ 236 * (remaining + 1) ∧ ∀ event ∈ trace, Granted g initial event := by
  induction remaining generalizing i s counts with
  | zero =>
    obtain ⟨t, trace, walked, next, a, df, bound, grant⟩ := slot_round_granted entry cursor listed args direction
    have exit : ¬ i + 1 < slots := by omega
    have finished : i + 1 = slots := by omega
    have c60 : Cursor initial 60 t := by simpa only [if_neg exit] using next
    have a := finished ▸ a
    rw [slotFold_step _ _ listed, finished, slotFold_done]
    exact ⟨t, trace, walked, c60, a, df, bound, grant⟩
  | succ n ih =>
    obtain ⟨u, first, prefixRun, next, a, df, bound, grant⟩ := slot_round_granted entry cursor listed args direction
    have enough : i + 1 < slots := by omega
    have nextFuel : n + (i + 1) + 1 = slots := by omega
    have loop : Cursor initial 32 u := by simpa only [if_pos enough] using next
    obtain ⟨t, tail, suffix, endCursor, final, finalDf, tailBound, tailGrant⟩ := ih enough nextFuel loop a df
    rw [slotFold_step _ _ listed]
    refine ⟨t, first ++ tail, prefixRun.append suffix, endCursor, final, finalDf, ?_, ?_⟩
    · rw [List.length_append]
      omega
    · intro e seen
      rcases List.mem_append.mp seen with h | h
      · exact grant e h
      · exact tailGrant e h

end Discv5.IPFits.X86_64
