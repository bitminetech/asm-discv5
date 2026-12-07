import Proofs.Discv5ChallengeFindX86_64Probe
import Proofs.Discv5ChallengeFindX86_64Spare

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

def matchBoth (s : Cpu) (i : Nat) : Bool := fieldMatches s i false && fieldMatches s i true

theorem field_id (s : Cpu) (i : Nat) : fieldMatches s i false = matchesID (request s) (slotData s i) := rfl
theorem field_endpoint (s : Cpu) (i : Nat) :
    fieldMatches s i true = matchesEndpoint (endpointBytes s) (slotData s i) := rfl

def matchTrace (s : Cpu) (i : Nat) : List Access :=
  let p := slotAddress (table s) i
  idTrace s p ++
    if fieldMatches s i false then endpointTrace s p ++
      (if fieldMatches s i true then [event s.rip 38, event s.rip 39] else [])
    else []

private theorem live_probe {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial) {i count : Nat}
    (listed : i < slotCount) (ready : LoopState initial s 26 i count) :
    ∃ t, Replay initial.rip (continuation initial) s (matchTrace initial i) t ∧
      (if matchBoth initial i then Cursor initial 61 t ∧ t.regs.rsp = spillAddress initial 9 ∧
          t.regs.rax = slotAddress (table initial) i
       else LoopState initial t 40 i count) ∧ t.regs.r14 = s.regs.r14 ∧
      ∀ j < slotCount, t.mem.readSize .q (sentAddress initial j) = s.mem.readSize .q (sentAddress initial j) := by
  obtain ⟨u, id, next, spare, memory⟩ := compare_identifier callee entry listed ready
  cases idMatches : fieldMatches initial i false
  · rw [idMatches] at next
    refine ⟨u, ?_, ?_, spare, memory⟩
    · simpa only [matchTrace, idMatches, Bool.false_eq_true, if_false, List.append_nil] using id
    · simpa only [matchBoth, idMatches, Bool.false_and, Bool.false_eq_true, if_false] using next
  · rw [idMatches] at next
    obtain ⟨t, ep, last, kept, moreMem⟩ := compare_endpoint callee entry listed next
    refine ⟨t, ?_, ?_, kept.trans spare, fun k valid => (moreMem k valid).trans (memory k valid)⟩
    · simpa only [matchTrace, idMatches, Bool.true_eq, if_true] using id.append ep
    · simpa only [matchBoth, idMatches, Bool.true_and] using last

def currentSent (s : Cpu) (i : Nat) : Address :=
  if expired (clock s) (slotData s i) then 0 else (slotData s i).sent

def hit (s : Cpu) (i : Nat) : Bool := usable s i && matchBoth s i

def roundTrace (s : Cpu) (i : Nat) (spare : Spare) : List Access :=
  expiryTrace s i ++
    if usable s i then matchTrace s i ++ (if matchBoth s i then [] else occupiedTrace s i spare)
    else freeTrace s spare

theorem scan_round {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial) {i count : Nat}
    (listed : i < slotCount) (ready : LoopState initial s 18 i count)
    (untouched : s.mem.readSize .q (sentAddress initial i) = (slotData initial i).sent)
    (spare : Spare) (old : SpareOK initial s i spare) :
    ∃ t, Replay initial.rip (continuation initial) s (roundTrace initial i spare) t ∧
      (∀ j < slotCount, t.mem.readSize .q (sentAddress initial j) =
        (sentAfter initial s.mem i).readSize .q (sentAddress initial j)) ∧
      (if hit initial i then Cursor initial 61 t ∧ t.regs.rsp = spillAddress initial 9 ∧
          t.regs.rax = slotAddress (table initial) i
       else LoopState initial t 54 i count ∧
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
    have empty : u.mem.readSize .q (sentAddress initial i) = 0#64 := by
      rw [memory, sentAfter]
      split
      · rw [clear_read_sent entry listed listed, if_pos rfl]
      · rename_i valid
        exact untouched.trans (freeOfLive valid)
    have now : currentSent initial i = 0#64 := by
      unfold currentSent
      split
      · rfl
      · rename_i valid
        exact freeOfLive valid
    obtain ⟨t, choose, next, mem, ok⟩ := remember_free entry listed gate spare spareOK empty
    refine ⟨t, ?_, fun j _ => congrArg (·.readSize .q (sentAddress initial j)) (mem.trans memory), ?_⟩
    · simpa only [roundTrace, live, Bool.false_eq_true, if_false] using age.append choose
    · simpa only [hit, live, Bool.false_and, Bool.false_eq_true, if_false, now] using And.intro next ok
  · rw [live] at gate
    have notExpired := usable_not_expired live
    have same : u.mem = s.mem := by simpa [sentAfter, notExpired] using memory
    obtain ⟨v, compare, result, keep, mem⟩ := live_probe callee entry listed gate
    have agree (j : Nat) (hj : j < slotCount) :
        v.mem.readSize .q (sentAddress initial j) = (sentAfter initial s.mem i).readSize .q (sentAddress initial j) :=
      (mem j hj).trans (congrArg (·.readSize .q (sentAddress initial j)) memory)
    cases matched : matchBoth initial i
    · rw [matched] at result
      have read : v.mem.readSize .q (sentAddress initial i) = (slotData initial i).sent :=
        (mem i listed).trans ((congrArg (·.readSize .q (sentAddress initial i)) same).trans untouched)
      obtain ⟨t, rememberRun, next, lastMem, lastSpare⟩ :=
        remember_live entry listed result spare (spareOK.transport keep (fun j hi => mem j (by omega))) read
      refine ⟨t, ?_, fun j hj => (congrArg (·.readSize .q (sentAddress initial j)) lastMem).trans (agree j hj), ?_⟩
      · simpa only [roundTrace, live, matched, Bool.true_eq, if_true, Bool.false_eq_true, if_false]
          using age.append (compare.append rememberRun)
      · simpa only [hit, live, matched, Bool.true_and, Bool.false_eq_true, if_false,
          currentSent, notExpired] using And.intro next lastSpare
    · rw [matched] at result
      refine ⟨v, ?_, agree, ?_⟩
      · simpa only [roundTrace, live, matched, Bool.true_eq, if_true, List.append_nil] using age.append compare
      · simpa only [hit, live, matched, Bool.true_and, Bool.true_eq, if_true] using result

end Discv5.ChallengeFind.X86_64
