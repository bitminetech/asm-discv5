import ImportedProofs.Discv5ReseedARM64.WrapperFetch
import ImportedProofs.Discv5ReseedARM64.WrapperRestore
import ImportedProofs.Discv5RandomReference

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word linkState)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure BranchWords where
  sha : BitVec 32
  copy : BitVec 32

def words (calls : BranchWords) : Array (BitVec 32) := #[
  0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
  0xa90573fb, 0xd10183ff, 0xaa0003f3, 0xaa0103f4, 0xaa0203f5, 0xb4000375,
  0xd2800809, 0xf90003e9, 0xd2800309, 0xf90007e9, 0xd2800509, 0xf9000be9,
  0xa9472a69, 0xa901abe9, 0xa9482a69, 0xa902abe9, 0xf9404a69, 0xf9001fe9,
  0x91000529, 0xf9004a69, 0x910003e0, 0x910103e1, calls.sha, 0xd2800402,
  0xeb0202bf, 0x9a8232a2, 0xcb0202b5, 0xaa1403e0, 0x910103e1, calls.copy,
  0xaa0003f4, 0x17ffffe6, 0x910183ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7,
  0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

/-- Both direct-call words normalized to their branch relocation placeholder. -/
def archive : List UInt8 :=
  ((words ⟨0x94000000,0x94000000⟩).toList.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def program (base : Word) (calls : BranchWords) : Program :=
  Program.ofWords base (words calls).toList [("discv5_random",base)] noSyscalls

structure Relocations (base sha copy : Word) (calls : BranchWords) : Prop where
  shaRelocation : decode calls.sha = some (.bl (sha - (base + 112#64)))
  copyRelocation : decode calls.copy = some (.bl (copy - (base + 140#64)))

theorem no_hooks (base pc : Word) (calls : BranchWords) :
    (program base calls).externAt? pc = none := by
  simp [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]

private theorem drop_words (l : List (BitVec 32)) (i : Nat) (inside : i < l.length) :
    (l.flatMap Program.wordToBytesLE).drop (4*i) =
      Program.wordToBytesLE l[i] ++ ((l.drop (i+1)).flatMap Program.wordToBytesLE) := by
  induction l generalizing i with
  | nil => simp at inside
  | cons w rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have bound : i < rest.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using inside
      simp only [List.flatMap_cons,Nat.mul_succ,List.getElem_cons_succ,List.drop_succ_cons]
      rw [Nat.add_comm (4*i) 4,← List.drop_drop]
      rw [show (Program.wordToBytesLE w ++ rest.flatMap Program.wordToBytesLE).drop 4 =
        rest.flatMap Program.wordToBytesLE by simp [Program.wordToBytesLE]]
      exact ih i bound

private theorem join_bytes (w : BitVec 32) :
    (w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8) = w := by
  bv_decide

theorem word_fetch (base : Word) (calls : BranchWords) (i : Fin 46) :
    (program base calls).fetch (base + BitVec.ofNat 64 (4*i.val)) =
      decode (words calls)[i.val]! := by
  have bound : 4*i.val < 2^64 := by have := i.isLt; omega
  have off : (program base calls).base = base := rfl
  simp only [Program.fetch,no_hooks,off,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  have within : i.val < (words calls).toList.length := i.isLt
  have actual : (program base calls).readWordOff (4*i.val) = some ((words calls).toList[i.val]'within) := by
    unfold Program.readWordOff
    rw [if_neg (by omega : ¬(4*i.val) % 4 ≠ 0)]
    change (match ((words calls).toList.flatMap Arm64.Program.wordToBytesLE).drop (4*i.val) with
      | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
      | _ => none) = _
    rw [drop_words _ _ within]
    exact congrArg some (join_bytes _)
  rw [actual,Option.bind_some]
  congr 1
  rw [getElem!_pos (words calls) _ (show i.val < (words calls).size from i.isLt)]
  rfl

theorem linked_step {base target : Word} {calls : BranchWords} {s : State} {i : Fin 46}
    (pc : s.pc = base + BitVec.ofNat 64 (4*i.val))
    (decoded : decode (words calls)[i.val]! = some (.bl (target - (base + BitVec.ofNat 64 (4*i.val)))))
    (loaded : (program base calls).CodeLoaded s.mem) (running : s.status = .Running) :
    Step (program base calls) s (linkState s target) := by
  have fetched : (program base calls).fetch s.pc =
      some (.bl (target - (base + BitVec.ofNat 64 (4*i.val)))) := by
    rw [pc,word_fetch,decoded]
  have dest : s.pc + (target - (base + BitVec.ofNat 64 (4*i.val))) = target := by
    rw [pc,BitVec.add_comm,BitVec.sub_add_cancel]
  have run := Step.exec running (loaded_fetch_of_fetch loaded fetched)
  have result : (program base calls).evalInst (.bl (target - (base + BitVec.ofNat 64 (4*i.val)))) s =
      linkState s target := by
    change (s.writeReg64 .x30 (s.pc + 4#64)).setPC _ = _
    rw [dest]
    rfl
  rwa [result] at run

theorem sha_step {base sha copy : Word} {calls : BranchWords} {s : State}
    (reloc : Relocations base sha copy calls) (pc : s.pc = base + 112#64)
    (loaded : (program base calls).CodeLoaded s.mem) (running : s.status = .Running) :
    Step (program base calls) s (linkState s sha) :=
  linked_step (i := ⟨28,by decide⟩) pc reloc.shaRelocation loaded running

theorem copy_step {base sha copy : Word} {calls : BranchWords} {s : State}
    (reloc : Relocations base sha copy calls) (pc : s.pc = base + 140#64)
    (loaded : (program base calls).CodeLoaded s.mem) (running : s.status = .Running) :
    Step (program base calls) s (linkState s copy) :=
  linked_step (i := ⟨35,by decide⟩) pc reloc.copyRelocation loaded running

theorem sequential_steps (base : Word) (calls : BranchWords) (words' : List (BitVec 32))
    (s out : State) (offset : Nat)
    (sequential : SequentialWords words') (bound : offset + words'.length ≤ 46)
    (identity : ∀ (i : Nat) (hi : i < words'.length), words'[i] = (words calls)[offset + i]!)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * offset))
    (loaded : (program base calls).CodeLoaded s.mem)
    (executed : runWords words' s = some out) (running : out.status = .Running) :
    Steps (program base calls) s out ∧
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
      have tailIdentity (i : Nat) (hi : i < rest.length) : rest[i] = (words calls)[(offset + 1) + i]! := by
        have before := identity (i + 1) (by simp only [List.length_cons]; omega)
        have add : offset + (i + 1) = (offset + 1) + i := by omega
        simpa only [List.getElem_cons_succ, add] using before
      obtain ⟨tailPath, finalPC⟩ := ih mid (offset + 1)
        sequential.tail (by simp only [List.length_cons] at bound; omega) tailIdentity nextAddress
          (permitted_codeLoaded instruction allowed s loaded) executed
      have headWord : word = (words calls)[offset]! := by
        simpa only [List.getElem_cons_zero, Nat.add_zero] using identity 0 (by simp)
      have fetched : (program base calls).fetch s.pc = some instruction := by
        rw [pc, word_fetch base calls ⟨offset, by simp only [List.length_cons] at bound; omega⟩, ← headWord, decoded]
      have step : Step (program base calls) s mid := by
        have fetchedMem := loaded_fetch_of_fetch loaded fetched
        have execution : (program base calls).evalInst instruction s = mid := by
          change execInstWithSvc (evalSvc noSyscalls) instruction s = _
          cases instruction <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed <;> rfl
        rw [← execution]
        exact .exec nowRunning fetchedMem
      exact ⟨.step step tailPath,
        by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using finalPC⟩


end Discv5.Random.ARM64
