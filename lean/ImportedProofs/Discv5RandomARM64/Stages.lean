import ImportedProofs.Discv5RandomARM64.Image

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word)

def segment (calls : BranchWords) (offset count : Nat) : List (BitVec 32) :=
  ((words calls).toList.drop offset).take count

theorem segment_identity (calls : BranchWords) (offset count i : Nat)
    (hi : i < (segment calls offset count).length) :
    (segment calls offset count)[i] = (words calls)[offset+i]! := by
  have covering : offset + i < (words calls).size := by
    simp only [segment, List.length_take, List.length_drop, Array.length_toList] at hi
    omega
  simp only [segment, List.getElem_take, List.getElem_drop, Array.getElem_toList]
  rw [getElem!_pos (words calls) _ covering]

theorem guard_fetch (base : Word) (calls : BranchWords) :
    (program base calls).fetch (base + 44#64) = some (.cbz .W64 false .x21 108#64) :=
  (word_fetch base calls ⟨11,by decide⟩).trans (show decode 0xb4000375#32 = _ from by decide +kernel)

theorem back_fetch (base : Word) (calls : BranchWords) :
    (program base calls).fetch (base + 148#64) = some (.b (-104#64)) :=
  (word_fetch base calls ⟨37,by decide⟩).trans (show decode 0x17ffffe6#32 = _ from by decide +kernel)

theorem csel_fetch (base : Word) (calls : BranchWords) :
    ∃ op, decode 0x9a8232a2#32 = some op ∧
      (program base calls).fetch (base + 124#64) = some op := by
  have d : (decode 0x9a8232a2#32).isSome = true := by decide +kernel
  cases h : decode 0x9a8232a2#32 with
  | none => simp [h] at d
  | some op => exact ⟨op,rfl,(word_fetch base calls ⟨31,by decide⟩).trans h⟩

def afterGuard (s : State) : State :=
  s.setPC (s.pc + if s.readReg64 .x21 = 0 then 108#64 else 4#64)

theorem guard_step {base : Word} {calls : BranchWords} {s : State} (pc : s.pc = base + 44#64)
    (running : s.status = .Running) (loaded : (program base calls).CodeLoaded s.mem) :
    Step (program base calls) s (afterGuard s) := by
  have f := guard_fetch base calls
  rw [← pc] at f
  have stepped := Step.exec running (loaded_fetch_of_fetch loaded f)
  have effect : (program base calls).evalInst (.cbz .W64 false .x21 108#64) s = afterGuard s := by
    by_cases h : s.readReg64 .x21 = 0#64
    all_goals
      change execInstWithSvc noSyscalls (.cbz .W64 false .x21 108#64) s = _
      simp [execInstWithSvc, afterGuard, State.advancePC, State.setPC, State.readReg, h]
  exact effect ▸ stepped

theorem back_step {base : Word} {calls : BranchWords} {s : State} (pc : s.pc = base + 148#64)
    (running : s.status = .Running) (loaded : (program base calls).CodeLoaded s.mem) :
    Step (program base calls) s (s.setPC (base + 44#64)) := by
  have f := back_fetch base calls
  rw [← pc] at f
  have stepped := Step.exec running (loaded_fetch_of_fetch loaded f)
  have effect : (program base calls).evalInst (.b (-104#64)) s = s.setPC (base + 44#64) := by
    change s.setPC (s.pc + -104#64) = _
    rw [pc,BitVec.add_assoc]
    rfl
  exact effect ▸ stepped

def prepare (calls : BranchWords) : List (BitVec 32) := segment calls 12 16

def compareCount (calls : BranchWords) : List (BitVec 32) := segment calls 29 2

def copyArguments (calls : BranchWords) : List (BitVec 32) := segment calls 32 3

def restore (calls : BranchWords) : List (BitVec 32) := segment calls 38 7

theorem prepare_sequential (calls : BranchWords) : SequentialWords (prepare calls) := by
  rw [show prepare calls = prepare ⟨0,0⟩ from rfl]
  apply sequentialWords_of_all
  decide +kernel

theorem compare_sequential (calls : BranchWords) : SequentialWords (compareCount calls) := by
  rw [show compareCount calls = compareCount ⟨0,0⟩ from rfl]
  apply sequentialWords_of_all
  decide +kernel

theorem copy_args_sequential (calls : BranchWords) : SequentialWords (copyArguments calls) := by
  rw [show copyArguments calls = copyArguments ⟨0,0⟩ from rfl]
  apply sequentialWords_of_all
  decide +kernel

theorem restore_sequential (calls : BranchWords) : SequentialWords (restore calls) := by
  rw [show restore calls = restore ⟨0,0⟩ from rfl]
  apply sequentialWords_of_all
  decide +kernel

theorem restore_runs (calls : BranchWords) (s : State)
    (aligned : (Discv5.Reseed.ARM64.releaseState s).spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead
      ((Discv5.Reseed.ARM64.releaseState s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runWords (restore calls) s = some (Discv5.Reseed.ARM64.restored s) :=
  Discv5.Reseed.ARM64.restore_runs 0 s aligned canRead

end Discv5.Random.ARM64
