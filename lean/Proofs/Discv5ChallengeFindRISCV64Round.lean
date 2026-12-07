import Proofs.Discv5ChallengeFindRISCV64Probe
import Proofs.Discv5ChallengeFindRISCV64Spare

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option Elab.async false
set_option maxRecDepth 4500
set_option maxHeartbeats 1700000

def matchBoth (p : Placement) (s : Machine) (i : Nat) : Bool :=
  fieldMatches p s i false && fieldMatches p s i true

def hit (p : Placement) (s : Machine) (i : Nat) : Bool := usable p s i && matchBoth p s i

def currentSent (p : Placement) (s : Machine) (i : Nat) : Address :=
  if expired (clock p s) (slotData p s i) then 0 else (slotData p s i).sent

def matchTrace (p : Placement) (s : Machine) (base : Address) (i : Nat) : List Access :=
  probeFieldTrace p s base i false ++
    if fieldMatches p s i false then probeFieldTrace p s base i true ++
      (if fieldMatches p s i true then [event base 42, event base 43] else [])
    else []

def roundTrace (p : Placement) (s : Machine) (base : Address) (i : Nat) (spare : Spare) : List Access :=
  expiryTrace p s base i ++ if usable p s i then
    matchTrace p s base i ++ (if matchBoth p s i then [] else occupiedTrace p s base i spare)
    else freeTrace p s base spare

private theorem selectMatch {p : Placement} {initial s : Machine} {base : Address} (entry : Entry p initial base)
    {i n : Nat} (ready : LoopState p initial base 42 s i n) :
    ∃ t, BodyReplay base (link initial) s [event base 42, event base 43] t ∧ Cursor p initial base 61 t ∧
      t.regs.get? .x10 = some (slotAddress (table p initial) i) ∧ t.regs.get? .x22 = s.regs.get? .x22 ∧ t.mem = s.mem := by
  let selected := slotAddress (table p initial) i
  have arg : Gpr.read (prepared base 42 s) .x20 = some selected :=
    (read_put_other _ _ _ _ (by decide)).trans ready.slot
  obtain ⟨move, at43⟩ := ready.cursor.moveAt (j := 43) entry .x10 .x20 selected arg rfl rfl
  obtain ⟨jump, at61⟩ := at43.jumpAt (j := 61) entry 58 rfl rfl
  refine ⟨_, move.append jump, at61, ?_, ?_, rfl⟩
  · simp (config := {decide := true}) only [jumpTo, writeAdvance, Gpr.write, prepared, read_put_other, read_put, selected]
  · simp (config := {decide := true}) only [jumpTo, writeAdvance, Gpr.write, prepared, read_put_other]

private theorem liveProbe {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) {i n : Nat} (listed : i < slotCount)
    (ready : LoopState p initial base 32 s i n) :
    ∃ t, Replay base (link initial) s (matchTrace p initial base i) t ∧
      (if matchBoth p initial i then Cursor p initial base 61 t ∧
          t.regs.get? .x10 = some (slotAddress (table p initial) i)
       else LoopState p initial base 44 t i n) ∧ t.regs.get? .x22 = s.regs.get? .x22 ∧ t.mem = s.mem := by
  obtain ⟨u, id, next, spare, mem⟩ := probe_field callee entry false listed ready
  cases idHit : fieldMatches p initial i false
  · rw [idHit] at next
    exact ⟨u, by simpa [matchTrace, idHit] using id, by simpa [matchBoth, idHit] using next, spare, mem⟩
  · rw [idHit] at next
    obtain ⟨v, ep, done, reserve, same⟩ := probe_field callee entry true listed next
    cases epHit : fieldMatches p initial i true
    · rw [epHit] at done
      exact ⟨v, by simpa [matchTrace, idHit, epHit] using id.append ep,
        by simpa [matchBoth, idHit, epHit] using done, reserve.trans spare, same.trans mem⟩
    · rw [epHit] at done
      obtain ⟨t, selected, final, result, kept, memory⟩ := selectMatch entry done
      exact ⟨t, by simpa [matchTrace, idHit, epHit, List.append_assoc] using id.append (ep.append selected.raw),
        by simpa [matchBoth, idHit, epHit] using And.intro final result,
        kept.trans (reserve.trans spare), memory.trans (same.trans mem)⟩

theorem scan_round {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) {i n : Nat} (listed : i < slotCount)
    (ready : LoopState p initial base 26 s i n)
    (untouched : mappedBytes (view p s) (sentAddress p initial i) 8 = (slotData p initial i).sent)
    (spare : Spare) (old : SpareOK p initial s i spare) :
    ∃ t, Replay base (link initial) s (roundTrace p initial base i spare) t ∧
      t.mem = (sentAfter p initial s i).mem ∧
      (if hit p initial i then Cursor p initial base 61 t ∧
          t.regs.get? .x10 = some (slotAddress (table p initial) i)
       else LoopState p initial base 55 t i n ∧ SpareOK p initial t (i+1) (remember spare i (currentSent p initial i))) := by
  obtain ⟨u, age, gate, reserve, memory⟩ := expiry entry listed ready untouched
  have spareOK := old.transport (t := u) reserve (fun j before => by
    unfold view
    rw [memory]
    unfold sentAfter
    split
    · exact (clear_read_sent entry listed (Nat.lt_trans before listed)).trans (by rw [if_neg (by omega : j ≠ i)] <;> rfl)
    · rfl)
  cases live : usable p initial i
  · rw [live] at gate
    have freeOfLive (valid : ¬ expired (clock p initial) (slotData p initial i) = true) :
        (slotData p initial i).sent = 0#64 := by
      have notExpired := Bool.eq_false_iff.mpr valid
      have zero : ((slotData p initial i).sent != 0#64) = false := by
        simpa only [usable, notExpired, Bool.not_false, Bool.and_true] using live
      rw [bne] at zero
      apply beq_iff_eq.mp
      cases h : (slotData p initial i).sent == 0#64
      · simp [h] at zero
      · rfl
    have empty : mappedBytes (view p u) (sentAddress p initial i) 8 = 0#64 := by
      unfold view
      rw [memory]
      unfold sentAfter
      split
      · exact (clear_read_sent entry listed listed).trans (if_pos rfl)
      · rename_i valid
        exact untouched.trans (freeOfLive valid)
    have now : currentSent p initial i = 0#64 := by
      unfold currentSent
      split
      · rfl
      · rename_i valid
        exact freeOfLive valid
    obtain ⟨t, choose, next, mem, ok⟩ := remember_free entry listed gate spare spareOK empty
    refine ⟨t, ?_, mem.trans memory, ?_⟩
    · simpa only [roundTrace, live, Bool.false_eq_true, if_false] using age.raw.append choose.raw
    · simpa only [hit, live, Bool.false_and, Bool.false_eq_true, if_false, now] using And.intro next ok
  · rw [live] at gate
    have alive : (slotData p initial i).sent ≠ 0#64 := by
      intro zero
      simp [usable, zero] at live
    have notExpired := usable_not_expired live
    have same : u.mem = s.mem := by simpa [sentAfter, notExpired] using memory
    obtain ⟨v, compare, result, keep, mem⟩ := liveProbe callee entry listed gate
    cases matched : matchBoth p initial i
    · rw [matched] at result
      have read : mappedBytes (view p v) (sentAddress p initial i) 8 = (slotData p initial i).sent := by
        unfold view at *
        rw [mem, same]
        exact untouched
      obtain ⟨t, rememberRun, next, lastMem, lastSpare⟩ :=
        remember_occupied entry listed result spare (spareOK.transport keep (fun _ _ => by unfold view; rw [mem])) alive read
      refine ⟨t, ?_, lastMem.trans (mem.trans memory), ?_⟩
      · simpa only [roundTrace, live, matched, Bool.true_eq, if_true, Bool.false_eq_true, if_false]
          using age.raw.append (compare.append rememberRun.raw)
      · simpa only [hit, live, matched, Bool.true_and, Bool.false_eq_true, if_false,
          currentSent, notExpired] using And.intro next lastSpare
    · rw [matched] at result
      refine ⟨v, ?_, mem.trans memory, ?_⟩
      · simpa only [roundTrace, live, matched, Bool.true_eq, if_true, List.append_nil] using age.raw.append compare
      · simpa only [hit, live, matched, Bool.true_and, Bool.true_eq, if_true] using result

end Discv5.ChallengeFind.RISCV64
