import Proofs.Discv5LogDistanceEthLib
import Proofs.Discv5LookupDistancesARM64ScalarReplay
import Proofs.Discv5LookupDistancesARM64Restore

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (setupTrace savedBytes saved_length)

def initialTrace (s : State) : List Access := setupTrace s ++ [⟨s.pc + 28, none, none⟩]

def fullTrace (s : State) (call : List Discv5.LogDistance.ARM64.Access) (path : List (Fin 40)) : List Access :=
  initialTrace s ++ call.map logAccess ++ scalarTrace s.pc path ++ restoreTrace s ++ returnTrace s

def distance (s : State) : Nat := Discv5.LogDistance.reference (targetValue s) (remoteValue s)

theorem return_output (s t : State) : output (returned s t) = output t := rfl

theorem return_sp (s t : State) : (returned s t).sp = s.sp := rfl

theorem return_regs (s t : State) : Nonvolatile s (returned s t) := by
  intro i low high
  have register : i = BitVec.ofNat 5 i.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt]
  have cases : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨ i.toNat = 24 ∨
      i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨ i.toNat = 29 ∨ i.toNat = 30 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [register, h]; rfl)

structure Execution (initial final : State) (trace : List Access) : Prop where
  completed : Completed initial final trace
  result : output final = reference (targetValue initial) (remoteValue initial)
  sp : final.sp = initial.sp
  running : final.status = .Running
  regs : Nonvolatile initial final
  ambient : ambient final = ambient initial
  memory : final.mem = initial.mem.writeBytes (stack initial).base (savedBytes initial 6)
  bound : trace.length ≤ 96
  decomposition : ∃ child childTrace path,
    Discv5.LogDistance.ARM64.Completed (entered initial) child childTrace ∧
    (scalarRun 42 (scalarStart (distance initial))).map Prod.snd = some path ∧
    trace = fullTrace initial childTrace path

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem execute (callee : Discv5.LogDistance.ARM64.EqualStatement) {s : State} (entry : Entry s) :
    ∃ t trace, Execution s t trace := by
  obtain ⟨child, log, ran, logLength, _, _⟩ := callee.termination (entered s) (callee_entry entry)
  obtain ⟨childPC, childSP, childRunning, childFrame⟩ := callee.abi _ _ _ (callee_entry entry) ran
  have childMem := (callee.memorySafety _ _ _ (callee_entry entry) ran).2
  have spillMem := childMem.trans (entered_mem s)
  have loaded : ImageLoaded s.pc child.mem := by
    rw [spillMem]
    exact caller_image_spill (s := s) entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have childValue := callee.reference _ _ _ (callee_entry entry) ran
  obtain ⟨left, right⟩ := entered_ids entry
  rw [left, right] at childValue
  have value : child.readReg64 .x0 = BitVec.ofNat 64 (distance s) := childValue
  have close : distance s < 257 := Nat.lt_succ_of_le (Discv5.LogDistance.reference_le_256 (targetValue s) (remoteValue s))
  have result := scalar_result_finite ⟨distance s, close⟩
  unfold scalarResult at result
  cases run : scalarRun 42 (scalarStart (distance s)) with
  | none => simp [run] at result
  | some answer =>
    obtain ⟨small, path⟩ := answer
    have smallResult : output small = reference (targetValue s) (remoteValue s) := by
      change (scalarRun 42 (scalarStart (distance s))).map (fun (state, _) => output state) =
        some (reference (targetValue s) (remoteValue s)) at result
      rw [run] at result
      exact Option.some.inj result
    obtain ⟨large, math, agreement, finalPc, frame, width⟩ :=
      scalar_replay entry run loaded childRunning (scalar_start_match childPC value)
    have outputLarge : output large = output small := by
      have data := agreement.2.1
      rw [finalPc] at data
      change [large.regs.read 0, large.regs.read 1] = [small.regs.read 0, small.regs.read 1] at data
      have eq := (List.cons.inj data)
      have eq₁ := (List.cons.inj eq.2).1
      exact Prod.ext eq.1 eq₁
    have outputFinal := (return_output s large).trans (outputLarge.trans smallResult)
    have finish : BeforeRestore s large :=
      ⟨agreement.1.trans (congrArg _ finalPc), frame.2.1.trans childSP,
        (congrArg State.status frame.2.2.1).trans childRunning, frame.1.trans spillMem⟩
    have replay := ((setup entry).append (invoke entry)).append (callee_replay callee entry ran)
    have replay := (replay.append math).append ((restore_five entry finish).append (restore_return entry finish))
    have ambientFinal : ambient (returned s large) = ambient s := by
      change ambient large = ambient s
      have same := congrArg ambient childFrame.ambient
      exact frame.2.2.1.trans same
    have length : (fullTrace s log path).length ≤ 96 := by
      simp only [fullTrace, List.length_append, List.length_map, scalarTrace,
        show (initialTrace s).length = 8 by rfl, show (restoreTrace s).length = 5 by rfl,
        show (returnTrace s).length = 2 by rfl]
      omega
    refine ⟨returned s large, fullTrace s log path, ⟨⟨?_, rfl⟩, outputFinal, return_sp s large,
      finish.running, return_regs s large, ambientFinal, finish.memory, length, ?_⟩⟩
    · simpa only [initialTrace, fullTrace, List.append_assoc] using replay
    · exact ⟨child, log, path, ran, by simp [run], rfl⟩

theorem execution_of_completed (callee : Discv5.LogDistance.ARM64.EqualStatement)
    {s t : State} {xs : List Access} (entry : Entry s) (run : Completed s t xs) : Execution s t xs := by
  obtain ⟨withState, withTrace, witness⟩ := execute callee entry
  obtain ⟨rfl, rfl⟩ := run.1.unique witness.completed.1 run.2 witness.completed.2
  exact witness

end Discv5.LookupDistances.ARM64
