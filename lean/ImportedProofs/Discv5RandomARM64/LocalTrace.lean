import ImportedProofs.Discv5RandomARM64.BranchTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word enteredState beforeBody)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

private theorem move_arguments_trace_run (s : State) :
    runWords [0xaa0103f4,0xaa0203f5] s = some (moveArguments s) := by
  rw [runWords_decode]
  change some (runDecoded [.logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
    .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0] s) = _
  simp (config := {decide := true}) [runDecoded, moveArguments, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.readReg, State.writeReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.write, RegFile.read, BitVec.add_assoc]

theorem entry_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base) (running : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem)
    (savedLoaded : (program base calls).CodeLoaded (enteredState s 96).mem)
    (save : runWords (Discv5.Reseed.ARM64.savePrefix 0) s = some (enteredState s 96)) :
    ∃ events, Trace (program base calls) s events (loopStart s) ∧ (loopStart s).pc = base + 44#64 := by
  let saved := enteredState s 96
  obtain ⟨_,start,afterSave⟩ := linear_stage base calls (segment calls 0 7) s saved 0
    (show SequentialWords (Discv5.Reseed.ARM64.savePrefix 0) by
      apply sequentialWords_of_all
      decide +kernel)
    (show 0 + 7 ≤ 46 by decide) (segment_identity calls 0 7)
    (by simpa using pc) loaded save (show saved.status = .Running from running)
  obtain ⟨_,allocated,afterAllocate⟩ := linear_stage base calls (segment calls 7 2) saved (beforeBody s) 7
    (show SequentialWords (Discv5.Reseed.ARM64.allocation 0) by
      apply sequentialWords_of_all
      decide +kernel)
    (show 7 + 2 ≤ 46 by decide) (segment_identity calls 7 2)
    afterSave savedLoaded (Discv5.Reseed.ARM64.run_allocate 0 s)
    (show (beforeBody s).status = .Running from running)
  obtain ⟨_,moved,afterMove⟩ := linear_stage base calls (segment calls 9 2) (beforeBody s) (loopStart s) 9
    (show SequentialWords ([0xaa0103f4,0xaa0203f5] : List (BitVec 32)) by
      apply sequentialWords_of_all
      decide +kernel)
    (show 9 + 2 ≤ 46 by decide) (segment_identity calls 9 2) afterAllocate savedLoaded
    (move_arguments_trace_run (beforeBody s)) (show (loopStart s).status = .Running from running)
  exact ⟨_,start.append (allocated.append moved),afterMove⟩

theorem initial_trace {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) :
    ∃ events, Trace (program base calls) s events (loopStart s) :=
  let ⟨events, path, _⟩ := entry_trace entry.pc entry.running entry.ownLoaded
    (save_preserves_own entry) (entry_save entry)
  ⟨events,path⟩

open Discv5.Reseed.ARM64 (writeHeaderField copyPair)

private theorem header_seq (calls : BranchWords) : SequentialWords (segment calls 12 6) := by
  rw [show segment calls 12 6 = segment ⟨0,0⟩ 12 6 from rfl]
  apply sequentialWords_of_all
  decide +kernel

private theorem key_seq (calls : BranchWords) : SequentialWords (segment calls 18 4) := by
  rw [show segment calls 18 4 = segment ⟨0,0⟩ 18 4 from rfl]
  apply sequentialWords_of_all
  decide +kernel

private theorem counter_seq (calls : BranchWords) : SequentialWords (segment calls 22 4) := by
  rw [show segment calls 22 4 = segment ⟨0,0⟩ 22 4 from rfl]
  apply sequentialWords_of_all
  decide +kernel

private theorem sha_args_seq (calls : BranchWords) : SequentialWords (segment calls 26 2) := by
  rw [show segment calls 26 2 = segment ⟨0,0⟩ 26 2 from rfl]
  apply sequentialWords_of_all
  decide +kernel

theorem prepare_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 48#64) (running : s.status = .Running) (key : KeyAccess s)
    (counter : CounterAccess s) (loaded : (program base calls).CodeLoaded s.mem)
    (headerLoaded : (program base calls).CodeLoaded (withHeader s).mem)
    (keyLoaded : (program base calls).CodeLoaded (withKey s).mem)
    (counterLoaded : (program base calls).CodeLoaded (counterUpdate (withKey s)).mem) :
    ∃ events, Trace (program base calls) s events (prepared s) ∧ (prepared s).pc = base + 112#64 := by
  have headerRun : runWords (segment calls 12 6) s = some (withHeader s) := by
    rw [runWords_decode]
    change some (runDecoded (writeHeaderField 64 0 ++ writeHeaderField 24 8 ++ writeHeaderField 40 16) s) = _
    rw [run_header _ key.aligned (by simpa using key.write 0) (key.write 1) (key.write 2)]
  obtain ⟨_, head, atKey⟩ := linear_stage base calls (segment calls 12 6) s (withHeader s) 12
    (header_seq calls) (show 12+6 ≤ 46 by decide) (segment_identity calls 12 6)
    pc loaded headerRun running
  have keyRun : runWords (segment calls 18 4) (withHeader s) = some (withKey s) := by
    rw [runWords_decode]
    rfl
  have keyRunning : (withKey s).status = .Running := (key_staged s key).status.trans running
  obtain ⟨_, keys, atCounter⟩ := linear_stage base calls (segment calls 18 4) (withHeader s)
    (withKey s) 18 (key_seq calls) (show 18+4 ≤ 46 by decide) (segment_identity calls 18 4)
    atKey headerLoaded keyRun keyRunning
  have counterRun : runWords (segment calls 22 4) (withKey s) = some (counterUpdate (withKey s)) := by
    rw [runWords_decode]
    change some (runDecoded advanceCounterCode (withKey s)) = _
    rw [staged_counter _ key counter]
  obtain ⟨_, update, atArgs⟩ := linear_stage base calls (segment calls 22 4) (withKey s)
    (counterUpdate (withKey s)) 22 (counter_seq calls) (show 22+4 ≤ 46 by decide)
    (segment_identity calls 22 4) atCounter keyLoaded counterRun keyRunning
  have argsRun : runWords (segment calls 26 2) (counterUpdate (withKey s)) = some (prepared s) := by
    rw [runWords_decode]
    exact congrArg some (sha_arguments_run _)
  obtain ⟨_, args, dest⟩ := linear_stage base calls (segment calls 26 2)
    (counterUpdate (withKey s)) (prepared s) 26 (sha_args_seq calls)
    (show 26+2 ≤ 46 by decide) (segment_identity calls 26 2) atArgs counterLoaded argsRun keyRunning
  exact ⟨_,head.append (keys.append (update.append args)),dest⟩

end Discv5.Random.ARM64
