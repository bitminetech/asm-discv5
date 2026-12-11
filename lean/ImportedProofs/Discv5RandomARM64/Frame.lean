import ImportedProofs.Discv5RandomARM64.Stages

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word enteredState beforeBody)
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

def entryWords (calls : BranchWords) : List (BitVec 32) := segment calls 0 11

theorem entry_sequential (calls : BranchWords) : SequentialWords (entryWords calls) := by
  rw [show entryWords calls = entryWords ⟨0,0⟩ from rfl]
  apply sequentialWords_of_all
  decide +kernel

def moveArguments (s : State) : State :=
  ((s.writeReg64 .x20 (s.readReg64 .x1)).writeReg64 .x21 (s.readReg64 .x2)).setPC (s.pc + 8#64)

def loopStart (s : State) : State := moveArguments (beforeBody s)

private theorem move_arguments_run (s : State) :
    runWords [0xaa0103f4,0xaa0203f5] s = some (moveArguments s) := by
  rw [runWords_decode]
  change some (runDecoded [.logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
    .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0] s) = _
  simp (config := {decide := true}) [runDecoded, moveArguments, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.readReg, State.writeReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.write, RegFile.read, BitVec.add_assoc]

theorem entry_steps {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base) (running : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem)
    (savedLoaded : (program base calls).CodeLoaded (enteredState s 96).mem)
    (save : runWords (Discv5.Reseed.ARM64.savePrefix 0) s = some (enteredState s 96)) :
    Steps (program base calls) s (loopStart s) ∧ (loopStart s).pc = base + 44#64 := by
  let saved := enteredState s 96
  obtain ⟨start,afterSave⟩ := sequential_steps base calls (segment calls 0 7) s saved 0
    (show SequentialWords (Discv5.Reseed.ARM64.savePrefix 0) by
      apply sequentialWords_of_all
      decide +kernel)
    (show 0 + 7 ≤ 46 by decide) (segment_identity calls 0 7)
    (by simpa using pc) loaded save (show saved.status = .Running from running)
  obtain ⟨allocated,afterAllocate⟩ := sequential_steps base calls (segment calls 7 2) saved (beforeBody s) 7
    (show SequentialWords (Discv5.Reseed.ARM64.allocation 0) by
      apply sequentialWords_of_all
      decide +kernel)
    (show 7 + 2 ≤ 46 by decide) (segment_identity calls 7 2)
    afterSave savedLoaded (Discv5.Reseed.ARM64.run_allocate 0 s)
    (show (beforeBody s).status = .Running from running)
  obtain ⟨moved,afterMove⟩ := sequential_steps base calls (segment calls 9 2) (beforeBody s) (loopStart s) 9
    (show SequentialWords ([0xaa0103f4,0xaa0203f5] : List (BitVec 32)) by
      apply sequentialWords_of_all
      decide +kernel)
    (show 9 + 2 ≤ 46 by decide) (segment_identity calls 9 2) afterAllocate savedLoaded
    (move_arguments_run (beforeBody s)) (show (loopStart s).status = .Running from running)
  exact ⟨Discv5.Reseed.ARM64.wrapper_steps_trans start
    (Discv5.Reseed.ARM64.wrapper_steps_trans allocated moved), afterMove⟩

theorem exit_steps {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 152#64) (running : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem)
    (aligned : (Discv5.Reseed.ARM64.releaseState s).spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead
      ((Discv5.Reseed.ARM64.releaseState s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Steps (program base calls) s (Discv5.Reseed.ARM64.returned s) := by
  let restored := Discv5.Reseed.ARM64.restored s
  obtain ⟨path,addr⟩ := sequential_steps base calls (restore calls) s restored 38
    (restore_sequential calls) (show 38+7 ≤ 46 by decide) (segment_identity calls 38 7)
    pc loaded (restore_runs _ _ aligned canRead) running
  have loaded' : (program base calls).CodeLoaded restored.mem := loaded
  have f : (program base calls).fetch (base + 180#64) = some (.ret .x30) :=
    (word_fetch base calls ⟨45,by decide⟩).trans (show decode 0xd65f03c0#32 = _ from by decide +kernel)
  change restored.pc = base + 180#64 at addr
  rw [← addr] at f
  have ret := Step.exec (show restored.status = .Running from running) (loaded_fetch_of_fetch loaded' f)
  exact Discv5.Reseed.ARM64.wrapper_steps_trans path (.step ret (.refl _))

end Discv5.Random.ARM64
