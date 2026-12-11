import ImportedProofs.Discv5HashARM64.Copy
import Proofs.ARM64.ImportedLinearFetch

namespace Discv5.Hash.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem drop_words (l : List (BitVec 32)) (i : Nat) (inside : i < l.length) :
    (l.flatMap Program.wordToBytesLE).drop (4 * i) =
      Program.wordToBytesLE l[i] ++ ((l.drop (i + 1)).flatMap Program.wordToBytesLE) := by
  induction l generalizing i with
  | nil => simp at inside
  | cons w rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have bound : i < rest.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using inside
      simp only [List.flatMap_cons, Nat.mul_succ, List.getElem_cons_succ, List.drop_succ_cons]
      rw [Nat.add_comm (4 * i) 4, ← List.drop_drop]
      rw [show (Program.wordToBytesLE w ++ rest.flatMap Program.wordToBytesLE).drop 4 = rest.flatMap Program.wordToBytesLE by simp [Program.wordToBytesLE]]
      exact ih i bound

private theorem join_bytes (w : BitVec 32) :
    (w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8) = w := by
  bv_decide

theorem wrapper_no_hooks (base pc : Address) (calls : CallWords) :
    (program base calls).externAt? pc = none := by
  simp [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]

theorem wrapper_fetch (base : Address) (calls : CallWords) (i : Fin 33) :
    (program base calls).fetch (base + BitVec.ofNat 64 (4 * i.val)) =
      decode ((words calls)[i.val]!) := by
  have bound : 4 * i.val < 2 ^ 64 := by have := i.isLt; omega
  have off : (program base calls).base = base := rfl
  simp only [Program.fetch, wrapper_no_hooks, off, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have within : i.val < (words calls).length := i.isLt
  have actual : (program base calls).readWordOff (4 * i.val) =
      some ((words calls)[i.val]'within) := by
    unfold Program.readWordOff
    rw [if_neg (by omega : ¬(4 * i.val) % 4 ≠ 0)]
    change (match (((words calls)).flatMap Arm64.Program.wordToBytesLE).drop (4 * i.val) with
      | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
      | _ => none) = _
    rw [drop_words _ _ within]
    exact congrArg some (join_bytes _)
  rw [actual, Option.bind_some]
  congr 1
  rw [getElem!_pos (words calls) _ (show i.val < (words calls).length from i.isLt)]

inductive WrapperOperation : Instr → Prop where
  | permitted {ins : Instr} (safe : permittedInstruction ins = true) : WrapperOperation ins
  | call (offset : Address) : WrapperOperation (.bl offset)

/-- A memory-fetched path with one architectural observation per retired instruction. -/
inductive ObservedSteps (program : Program) : State → List InstructionObservation → State → Prop where
  | nil (s : State) : ObservedSteps program s [] s
  | step {s out : State} {instruction : Instr} {events : List InstructionObservation}
      (operation : WrapperOperation instruction)
      (live : s.status = .Running)
      (fetched : program.fetchMem s.mem s.pc = some instruction)
      (tail : ObservedSteps program (program.evalInst instruction s) events out) :
      ObservedSteps program s (instructionObservation instruction s :: events) out

theorem ObservedSteps.erase {p : Program} {s out : State} {events : List InstructionObservation}
    (run : ObservedSteps p s events out) : Steps p s out := by
  induction run with
  | nil => exact .refl _
  | step _ live fetched _ ih => exact .step (.exec live fetched) ih

theorem wrapper_sequential_observed (base : Address) (calls : CallWords) (words' : List (BitVec 32))
    (s out : State) (offset : Nat) {seen : List InstructionObservation}
    (sequential : SequentialWords words') (bound : offset + words'.length ≤ 33)
    (identity : ∀ (i : Nat) (hi : i < words'.length), words'[i] = (words calls)[offset + i]!)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * offset))
    (loaded : (program base calls).CodeLoaded s.mem)
    (observed : runWordsObserved words' s = some (out, seen)) (running : out.status = .Running) :
    ObservedSteps (program base calls) s seen out ∧
      out.pc = base + BitVec.ofNat 64 (4 * (offset + words'.length)) := by
  induction words' generalizing s offset seen with
  | nil =>
    simp only [runWordsObserved, Option.some.injEq, Prod.mk.injEq] at observed
    obtain ⟨rfl, rfl⟩ := observed
    exact ⟨.nil s, pc⟩
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWordsObserved, decoded] at observed
    | some instruction =>
      let mid := execInstWithSvc noSyscalls instruction s
      obtain ⟨tail, tailObserved, traceEq⟩ :=
        labeled_observed_cons word rest s out seen instruction decoded observed
      have executed : runWords rest mid = some out := by
        have erased := congrArg (Option.map Prod.fst) tailObserved
        rw [runWordsObserved_erases] at erased
        exact erased
      have stepSequential := sequential word (by simp) instruction decoded
      have allowed := sequential_permitted instruction stepSequential
      have nextRunning := runWords_running_before rest mid out sequential.tail.permitted executed running
      have nowRunning := permitted_running_before instruction allowed s nextRunning
      have nextAddress : mid.pc = base + BitVec.ofNat 64 (4 * (offset + 1)) := by
        rw [sequential_pc instruction stepSequential s nextRunning, pc]
        simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
      have tailIdentity (i : Nat) (hi : i < rest.length) : rest[i] = (words calls)[(offset + 1) + i]! := by
        have before := identity (i + 1) (by simp only [List.length_cons]; omega)
        have add : offset + (i + 1) = (offset + 1) + i := by omega
        simpa only [List.getElem_cons_succ, add] using before
      obtain ⟨tailPath, finalPC⟩ := ih mid (offset + 1)
        sequential.tail (by simp only [List.length_cons] at bound; omega) tailIdentity nextAddress
          (permitted_codeLoaded instruction allowed s loaded) tailObserved
      have headWord : word = (words calls)[offset]! := by
        simpa only [List.getElem_cons_zero, Nat.add_zero] using identity 0 (by simp)
      have fetched : (program base calls).fetch s.pc = some instruction := by
        rw [pc, wrapper_fetch base calls ⟨offset, by simp only [List.length_cons] at bound; omega⟩, ← headWord, decoded]
      have fetchedMem := loaded_fetch_of_fetch loaded fetched
      have execution : (program base calls).evalInst instruction s = mid := by
        change execInstWithSvc (evalSvc noSyscalls) instruction s = _
        cases instruction <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed <;> rfl
      rw [← execution] at tailPath
      rw [traceEq]
      exact ⟨.step (.permitted allowed) nowRunning fetchedMem tailPath,
        by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using finalPC⟩


theorem wrapper_sequential (base : Address) (calls : CallWords) (words' : List (BitVec 32))
    (s out : State) (offset : Nat)
    (sequential : SequentialWords words') (bound : offset + words'.length ≤ 33)
    (identity : ∀ (i : Nat) (hi : i < words'.length), words'[i] = (words calls)[offset + i]!)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * offset))
    (loaded : (program base calls).CodeLoaded s.mem)
    (executed : runWords words' s = some out) (running : out.status = .Running) :
    Steps (program base calls) s out ∧
      out.pc = base + BitVec.ofNat 64 (4 * (offset + words'.length)) := by
  obtain ⟨seen, observed⟩ := runWords_observed words' s out executed
  obtain ⟨path, pc⟩ := wrapper_sequential_observed base calls words' s out offset sequential bound
    identity pc loaded observed running
  exact ⟨path.erase, pc⟩

def callState (s : State) (target : Address) : State :=
  (s.writeReg64 .lr (s.pc + 4#64)).setPC target

theorem wrapper_call (base : Address) (calls : CallWords) (i : Fin 33)
    (s : State) (target : Address)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (loaded : (program base calls).CodeLoaded s.mem)
    (running : s.status = .Running)
    (direct : decode ((words calls)[i.val]!) = some (.bl (target - s.pc))) :
    Step (program base calls) s (callState s target) := by
  have fetch := wrapper_fetch base calls i
  rw [← pc, direct] at fetch
  have native := Step.exec running (loaded_fetch_of_fetch loaded fetch)
  change Step (program base calls) s (execInstWithSvc (evalSvc noSyscalls) (.bl (target - s.pc)) s) at native
  have address : s.pc + (target - s.pc) = target := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have executed : execInstWithSvc (evalSvc noSyscalls) (.bl (target - s.pc)) s = callState s target := by
    change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (target - s.pc)) = _
    rw [address]
    rfl
  rwa [executed] at native

open Crypto.Baseline (BorrowScope DataRace)

inductive ScheduledPath (program : Program) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) : Nat → State → List InstructionObservation → State → Prop where
  | nil (tick : Nat) (s : State) : ScheduledPath program env tick s [] s
  | step {tick : Nat} {s out : State} {ins : Instr} {rest : List InstructionObservation}
      (live : (env.advance tick s).status = .Running)
      (fetched : program.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some ins)
      (global : GlobalTail (execInstWithSvc noSyscalls ins (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation ins (env.advance tick s))) (env.event tick s))
      (keepsPeer : ∀ p, ¬scope.exclusive p →
        (execInstWithSvc noSyscalls ins (env.advance tick s)).mem.cells p = (env.advance tick s).mem.cells p)
      (keepsPermissions : ∀ p,
        (execInstWithSvc noSyscalls ins (env.advance tick s)).mem.perm p = (env.advance tick s).mem.perm p)
      (tail : ScheduledPath program env (tick + 1) (execInstWithSvc noSyscalls ins (env.advance tick s)) rest out) :
      ScheduledPath program env tick s (instructionObservation ins (env.advance tick s) :: rest) out

end Discv5.Hash.ARM64
