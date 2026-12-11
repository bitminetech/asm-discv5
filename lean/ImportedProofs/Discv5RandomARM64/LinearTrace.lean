import ImportedProofs.Discv5RandomARM64.Trace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word)
open Discv5.ARM64.SHA256 (observed_exec_and_enabled)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem linear_trace (base : Word) (calls : BranchWords) (code : List (BitVec 32))
    (s out : State) (obs : List InstructionObservation) (offset : Nat)
    (sequential : SequentialWords code) (bound : offset + code.length ≤ 46)
    (identity : ∀ (i : Nat) (hi : i < code.length), code[i] = (words calls)[offset + i]!)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * offset))
    (loaded : (program base calls).CodeLoaded s.mem)
    (observed : runWordsObserved code s = some (out, obs)) (running : out.status = .Running) :
    Trace (program base calls) s obs out := by
  induction code generalizing s offset obs with
  | nil =>
    simp only [runWordsObserved, Option.some.injEq, Prod.mk.injEq] at observed
    obtain ⟨rfl, rfl⟩ := observed
    exact .nil _ running
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWordsObserved, decoded] at observed
    | some op =>
      obtain ⟨tail, tailTrace, rfl⟩ := labeled_observed_cons word rest s out obs op decoded observed
      let mid := execInstWithSvc noSyscalls op s
      have stepSequential := sequential word (by simp) op decoded
      have allowed := sequential_permitted op stepSequential
      have executed := (observed_exec_and_enabled rest mid out tail tailTrace).1
      have nextRunning := runWords_running_before rest mid out sequential.tail.permitted executed running
      have nowRunning := permitted_running_before op allowed s nextRunning
      have nextAddress : mid.pc = base + BitVec.ofNat 64 (4 * (offset + 1)) := by
        rw [sequential_pc op stepSequential s nextRunning, pc]
        simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
      have tailIdentity (i : Nat) (hi : i < rest.length) : rest[i] = (words calls)[(offset + 1) + i]! := by
        have before := identity (i + 1) (by simp only [List.length_cons]; omega)
        have add : offset + (i + 1) = (offset + 1) + i := by omega
        simpa only [List.getElem_cons_succ, add] using before
      have tailRun := ih mid tail (offset + 1) sequential.tail
        (by simp only [List.length_cons] at bound; omega) tailIdentity nextAddress
        (permitted_codeLoaded op allowed s loaded) tailTrace
      have headWord : word = (words calls)[offset]! := by
        simpa only [List.getElem_cons_zero, Nat.add_zero] using identity 0 (by simp)
      have fetched : (program base calls).fetch s.pc = some op := by
        rw [pc, word_fetch base calls ⟨offset, by simp only [List.length_cons] at bound; omega⟩, ← headWord, decoded]
      exact .step (.inl (.inl allowed)) nowRunning (loaded_fetch_of_fetch loaded fetched) tailRun

theorem linear_trace_exists (base : Word) (calls : BranchWords) (code : List (BitVec 32)) (s out : State)
    (offset : Nat) (sequential : SequentialWords code) (bound : offset + code.length ≤ 46)
    (identity : ∀ (i : Nat) (hi : i < code.length), code[i] = (words calls)[offset + i]!)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * offset))
    (loaded : (program base calls).CodeLoaded s.mem)
    (run : runWords code s = some out) (alive : out.status = .Running) :
    ∃ events, Trace (program base calls) s events out := by
  obtain ⟨events,observed⟩ := runWords_observed code s out run
  exact ⟨events,linear_trace base calls code s out events offset sequential bound identity pc loaded observed alive⟩

theorem linear_stage (base : Word) (calls : BranchWords) (code : List (BitVec 32)) (s out : State)
    (offset : Nat) (sequential : SequentialWords code) (bound : offset + code.length ≤ 46)
    (identity : ∀ (i : Nat) (hi : i < code.length), code[i] = (words calls)[offset + i]!)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * offset))
    (loaded : (program base calls).CodeLoaded s.mem)
    (run : runWords code s = some out) (alive : out.status = .Running) :
    ∃ events, Trace (program base calls) s events out ∧
      out.pc = base + BitVec.ofNat 64 (4 * (offset + code.length)) := by
  obtain ⟨events,tr⟩ := linear_trace_exists base calls code s out offset sequential bound identity pc loaded run alive
  exact ⟨events,tr,(sequential_steps base calls code s out offset sequential bound identity pc loaded run alive).2⟩

end Discv5.Random.ARM64
