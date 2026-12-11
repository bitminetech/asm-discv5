import ImportedProofs.Discv5ReseedARM64.LocalSetup

namespace Discv5.Reseed.ARM64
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

theorem wrapper_no_hooks (base pc : Word) (branch : BitVec 32) :
    (wrapper base branch).externAt? pc = none := by
  simp [wrapper, Program.ofWords, Program.externAt?, Program.hookAtOff?]

theorem wrapper_fetch (base : Word) (branch : BitVec 32) (i : Fin 34) :
    (wrapper base branch).fetch (base + BitVec.ofNat 64 (4 * i.val)) =
      decode ((words branch)[i.val]!) := by
  have bound : 4 * i.val < 2 ^ 64 := by have := i.isLt; omega
  have off : (wrapper base branch).base = base := rfl
  simp only [Program.fetch, wrapper_no_hooks, off, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have within : i.val < (words branch).toList.length := i.isLt
  have actual : (wrapper base branch).readWordOff (4 * i.val) =
      some ((words branch).toList[i.val]'within) := by
    unfold Program.readWordOff
    rw [if_neg (by omega : ¬(4 * i.val) % 4 ≠ 0)]
    change (match (((words branch).toList).flatMap Arm64.Program.wordToBytesLE).drop (4 * i.val) with
      | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
      | _ => none) = _
    rw [drop_words _ _ within]
    exact congrArg some (join_bytes _)
  rw [actual, Option.bind_some]
  congr 1
  rw [getElem!_pos (words branch) _ (show i.val < (words branch).size from i.isLt)]
  rfl

theorem wrapper_fetch_child (base target : Word) (branch : BitVec 32) (s : State) :
    (wrapper base branch).fetchMem s.mem s.pc = (program target).fetchMem s.mem s.pc := by
  simp only [Program.fetchMem, wrapper_no_hooks, program_no_hooks]

theorem imported_step_on_wrapper (base target : Word) (branch : BitVec 32) {s u : State}
    (done : Step (program target) s u) : Step (wrapper base branch) s u := by
  cases done with
  | exec running fetched =>
      exact .exec running ((wrapper_fetch_child base target branch s).trans fetched)
  | halt_unmapped running fetched unhooked =>
      exact .halt_unmapped running ((wrapper_fetch_child base target branch s).trans fetched)
        (wrapper_no_hooks _ _ _)
  | extern _ hooked => simp only [program_no_hooks] at hooked; contradiction
  | extern_fault _ hooked => simp only [program_no_hooks] at hooked; contradiction

theorem imported_steps_on_wrapper (base target : Word) (branch : BitVec 32) {s u : State}
    (done : Steps (program target) s u) : Steps (wrapper base branch) s u := by
  induction done with
  | refl s => exact .refl s
  | step head _ ih => exact .step (imported_step_on_wrapper base target branch head) ih

theorem wrapper_sequential (base : Word) (branch : BitVec 32) (words' : List (BitVec 32))
    (s out : State) (offset : Nat)
    (sequential : SequentialWords words') (bound : offset + words'.length ≤ 34)
    (identity : ∀ (i : Nat) (hi : i < words'.length), words'[i] = (words branch)[offset + i]!)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * offset))
    (loaded : (wrapper base branch).CodeLoaded s.mem)
    (executed : runWords words' s = some out) (running : out.status = .Running) :
    Steps (wrapper base branch) s out ∧
      out.pc = base + BitVec.ofNat 64 (4 * (offset + words'.length)) := by
  induction words' generalizing s offset with
  | nil =>
    simp only [runWords, Option.some.injEq] at executed
    subst out
    exact ⟨.refl s, pc⟩
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWords, decoded] at executed
    | some instruction =>
      rw [runWords, decoded] at executed
      let mid := execInstWithSvc noSyscalls instruction s
      change runWords rest mid = some out at executed
      have stepSequential := sequential word (by simp) instruction decoded
      have allowed := sequential_permitted instruction stepSequential
      have nextRunning := runWords_running_before rest mid out sequential.tail.permitted executed running
      have nowRunning := permitted_running_before instruction allowed s nextRunning
      have nextAddress : mid.pc = base + BitVec.ofNat 64 (4 * (offset + 1)) := by
        rw [sequential_pc instruction stepSequential s nextRunning, pc]
        simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
      have tailIdentity (i : Nat) (hi : i < rest.length) : rest[i] = (words branch)[(offset + 1) + i]! := by
        have before := identity (i + 1) (by simp only [List.length_cons]; omega)
        have add : offset + (i + 1) = (offset + 1) + i := by omega
        simpa only [List.getElem_cons_succ, add] using before
      obtain ⟨tailPath, finalPC⟩ := ih mid (offset + 1)
        sequential.tail (by simp only [List.length_cons] at bound; omega) tailIdentity nextAddress
          (permitted_codeLoaded instruction allowed s loaded) executed
      have headWord : word = (words branch)[offset]! := by
        simpa only [List.getElem_cons_zero, Nat.add_zero] using identity 0 (by simp)
      have fetched : (wrapper base branch).fetch s.pc = some instruction := by
        rw [pc, wrapper_fetch base branch ⟨offset, by simp only [List.length_cons] at bound; omega⟩, ← headWord, decoded]
      have step : Step (wrapper base branch) s mid := by
        have fetchedMem := loaded_fetch_of_fetch loaded fetched
        have execution : (wrapper base branch).evalInst instruction s = mid := by
          change execInstWithSvc (evalSvc noSyscalls) instruction s = _
          cases instruction <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed <;> rfl
        rw [← execution]
        exact .exec nowRunning fetchedMem
      exact ⟨.step step tailPath,
        by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using finalPC⟩

end Discv5.Reseed.ARM64
