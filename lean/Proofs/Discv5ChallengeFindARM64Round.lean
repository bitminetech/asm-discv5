import Proofs.Discv5ChallengeFindARM64Probe
import Proofs.Discv5ChallengeFindARM64Spare

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

def matchBoth (s : State) (i : Nat) : Bool := fieldMatches s i false && fieldMatches s i true

theorem field_id (s : State) (i : Nat) : fieldMatches s i false = matchesID (request s) (slotData s i) := rfl
theorem field_endpoint (s : State) (i : Nat) :
    fieldMatches s i true = matchesEndpoint (endpointBytes s) (slotData s i) := rfl

def matchTrace (s : State) (i : Nat) : List Access :=
  let p := slotAddress (table s) i
  idTrace s p ++
    if fieldMatches s i false then endpointTrace s p ++
      (if fieldMatches s i true then [event s.pc 38, event s.pc 39] else [])
    else []

private theorem live_probe {initial s : State} (callee : CheckedCompare) (entry : Entry initial) {i count : Nat}
    (listed : i < slotCount) (live : usable initial i = true) (ready : LoopState initial s 28 i count) :
    ∃ t, Replay initial.pc (returnPC initial) s (matchTrace initial i) t ∧
      (if matchBoth initial i then Cursor initial 58 t ∧ t.readReg64 .x0 = slotAddress (table initial) i
       else LoopState initial t 40 i count) ∧ t.mem = s.mem ∧
      t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  have active : occupied initial.mem (slotAddress (table initial) i) = true := (Bool.and_eq_true_iff.mp live).1
  obtain ⟨u, id, next, mem, spare⟩ := compare_identifier callee entry listed active ready
  cases idMatches : fieldMatches initial i false
  · rw [idMatches] at next
    refine ⟨u, ?_, ?_, mem, spare⟩
    · simpa only [matchTrace, idMatches, Bool.false_eq_true, if_false, List.append_nil] using id
    · simpa only [matchBoth, idMatches, Bool.false_and, Bool.false_eq_true, if_false] using next
  · rw [idMatches] at next
    obtain ⟨t, ep, last, moreMem, kept⟩ := compare_endpoint callee entry listed active next
    refine ⟨t, ?_, ?_, moreMem.trans mem, kept.trans spare⟩
    · simpa only [matchTrace, idMatches, Bool.true_eq, if_true] using id.append ep
    · simpa only [matchBoth, idMatches, Bool.true_and] using last

theorem usable_not_expired {s : State} {i : Nat} (live : usable s i = true) :
    expired (clock s) (slotData s i) = false := by
  have h := (Bool.and_eq_true_iff.mp live).2
  cases ex : expired (clock s) (slotData s i)
  · rfl
  · simp [ex] at h

def currentSent (s : State) (i : Nat) : Address :=
  if expired (clock s) (slotData s i) then 0 else (slotData s i).sent

def hit (s : State) (i : Nat) : Bool := usable s i && matchBoth s i

def roundTrace (s : State) (i : Nat) (spare : Spare) : List Access :=
  expiryTrace s i ++
    if usable s i then matchTrace s i ++ (if matchBoth s i then [] else occupiedTrace s i spare)
    else freeTrace s spare

theorem scan_round {initial s : State} (callee : CheckedCompare) (entry : Entry initial) {i count : Nat}
    (listed : i < slotCount) (ready : LoopState initial s 21 i count)
    (untouched : s.mem.read64 (sentAddress initial i) = (slotData initial i).sent)
    (spare : Spare) (old : SpareOK initial s i spare) :
    ∃ t, Replay initial.pc (returnPC initial) s (roundTrace initial i spare) t ∧
      t.mem = sentAfter initial s.mem i ∧
      (if hit initial i then Cursor initial 58 t ∧ t.readReg64 .x0 = slotAddress (table initial) i
       else LoopState initial t 52 i count ∧
         SpareOK initial t (i + 1) (remember spare i (currentSent initial i))) := by
  obtain ⟨u, age, gate, reserve, memory⟩ := expiry entry listed ready untouched
  have spareOK := old.afterExpiry entry listed reserve memory
  cases live : usable initial i
  · rw [live] at gate
    have freeOfLive (valid : ¬ expired (clock initial) (slotData initial i) = true) :
        (slotData initial i).sent = 0#64 := by
      have notExpired := Bool.eq_false_iff.mpr valid
      have zero : ((slotData initial i).sent != 0#64) = false := by
        simpa only [usable, notExpired, Bool.not_false, Bool.and_true] using live
      rw [bne] at zero
      apply beq_iff_eq.mp
      cases h : (slotData initial i).sent == 0#64
      · simp [h] at zero
      · rfl
    have empty : u.mem.read64 (sentAddress initial i) = 0#64 := by
      rw [memory, sentAfter]
      split
      · rw [clear_read_sent entry listed listed, if_pos rfl]
        rfl
      · rename_i valid
        exact untouched.trans (freeOfLive valid)
    have now : currentSent initial i = 0#64 := by
      unfold currentSent
      split
      · rfl
      · rename_i valid
        exact freeOfLive valid
    obtain ⟨t, choose, next, mem, spareOK⟩ := remember_free entry listed gate spare spareOK empty
    refine ⟨t, ?_, mem.trans memory, ?_⟩
    · simpa only [roundTrace, live, Bool.false_eq_true, if_false] using age.append choose
    · simpa only [hit, live, Bool.false_and, Bool.false_eq_true, if_false, now] using And.intro next spareOK
  · rw [live] at gate
    have notExpired := usable_not_expired live
    have same : u.mem = s.mem := by simpa [sentAfter, notExpired] using memory
    obtain ⟨v, compare, result, mem, keep⟩ := live_probe callee entry listed live gate
    cases matched : matchBoth initial i
    · rw [matched] at result
      have read : v.mem.read64 (sentAddress initial i) = (slotData initial i).sent :=
        (congrArg (·.read64 (sentAddress initial i)) (mem.trans same)).trans untouched
      obtain ⟨t, rememberRun, next, lastMem, lastSpare⟩ :=
        remember_live entry listed result spare (spareOK.transport keep mem) read
      refine ⟨t, ?_, lastMem.trans (mem.trans memory), ?_⟩
      · simpa only [roundTrace, live, matched, Bool.true_eq, if_true, Bool.false_eq_true, if_false]
          using age.append (compare.append rememberRun)
      · simpa only [hit, live, matched, Bool.true_and, Bool.false_eq_true, if_false,
          currentSent, notExpired] using And.intro next lastSpare
    · rw [matched] at result
      refine ⟨v, ?_, mem.trans memory, ?_⟩
      · simpa only [roundTrace, live, matched, Bool.true_eq, if_true, List.append_nil] using age.append compare
      · simpa only [hit, live, matched, Bool.true_and, Bool.true_eq, if_true] using result

end Discv5.ChallengeFind.ARM64
