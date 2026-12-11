import ImportedProofs.Discv5RandomARM64.KeyPayload

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word writeHeaderField copyPair writeWords read64_eq_of_cells
  writeWords_outside writeWords_canRead writeWords_canWrite run_decoded_append wrapper_steps_trans)
set_option maxRecDepth 16384
set_option maxHeartbeats 700000

def prepared (s : State) : State := shaArguments (counterUpdate (withKey s))

structure CounterAccess (s : State) : Prop where
  read : s.mem.canRead (counterAddress s) 8 = true
  stash : s.mem.canWrite (privateCounter s) 8 = true
  write : s.mem.canWrite (counterAddress s) 8 = true
  apart : ∀ k : Fin 8, 56 ≤ (counterAddress s + BitVec.ofNat 64 k.val - s.sp).toNat

theorem old_counter (s : State) (key : KeyAccess s) (counter : CounterAccess s) :
    (withKey s).mem.read64 (counterAddress (withKey s)) =
      s.mem.read64 (counterAddress s) := by
  have staged := key_staged s key
  rw [counterAddress, staged.keyPtr, ← counterAddress, staged.mem]
  apply read64_eq_of_cells
  intro k
  exact writeWords_outside _ _ _ _ _ (counter.apart k)

theorem staged_counter (s : State) (key : KeyAccess s) (counter : CounterAccess s) :
    runDecoded advanceCounterCode (withKey s) = counterUpdate (withKey s) := by
  have staged := key_staged s key
  have address : counterAddress (withKey s) = counterAddress s := by
    simp only [counterAddress, staged.keyPtr]
  have stash : privateCounter (withKey s) = privateCounter s := by
    simp only [privateCounter, staged.stack]
  apply counter_runs
  · change (((withKey s).sp &&& 15#64) == 0#64) = true
    rw [staged.stack]
    exact key.aligned
  · rw [address, staged.mem]
    exact writeWords_canRead _ _ _ _ _ _ counter.read
  · simpa only [stash, staged.mem, writeWords_canWrite] using counter.stash
  · simpa only [address, staged.mem, canWrite_write64, writeWords_canWrite] using counter.write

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

theorem prepare_steps {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 48#64) (running : s.status = .Running) (key : KeyAccess s)
    (counter : CounterAccess s) (loaded : (program base calls).CodeLoaded s.mem)
    (headerLoaded : (program base calls).CodeLoaded (withHeader s).mem)
    (keyLoaded : (program base calls).CodeLoaded (withKey s).mem)
    (counterLoaded : (program base calls).CodeLoaded (counterUpdate (withKey s)).mem) :
    Steps (program base calls) s (prepared s) ∧ (prepared s).pc = base + 112#64 := by
  have headerRun : runWords (segment calls 12 6) s = some (withHeader s) := by
    rw [runWords_decode]
    change some (runDecoded (writeHeaderField 64 0 ++ writeHeaderField 24 8 ++ writeHeaderField 40 16) s) = _
    rw [run_header _ key.aligned (by simpa using key.write 0) (key.write 1) (key.write 2)]
  obtain ⟨head, atKey⟩ := sequential_steps base calls (segment calls 12 6) s (withHeader s) 12
    (header_seq calls) (show 12+6 ≤ 46 by decide) (segment_identity calls 12 6)
    pc loaded headerRun running
  have keyRun : runWords (segment calls 18 4) (withHeader s) = some (withKey s) := by
    rw [runWords_decode]
    rfl
  have keyRunning : (withKey s).status = .Running := (key_staged s key).status.trans running
  obtain ⟨keys, atCounter⟩ := sequential_steps base calls (segment calls 18 4) (withHeader s)
    (withKey s) 18 (key_seq calls) (show 18+4 ≤ 46 by decide) (segment_identity calls 18 4)
    atKey headerLoaded keyRun keyRunning
  have counterRun : runWords (segment calls 22 4) (withKey s) = some (counterUpdate (withKey s)) := by
    rw [runWords_decode]
    change some (runDecoded advanceCounterCode (withKey s)) = _
    rw [staged_counter _ key counter]
  obtain ⟨update, atArgs⟩ := sequential_steps base calls (segment calls 22 4) (withKey s)
    (counterUpdate (withKey s)) 22 (counter_seq calls) (show 22+4 ≤ 46 by decide)
    (segment_identity calls 22 4) atCounter keyLoaded counterRun keyRunning
  have argsRun : runWords (segment calls 26 2) (counterUpdate (withKey s)) = some (prepared s) := by
    rw [runWords_decode]
    exact congrArg some (sha_arguments_run _)
  obtain ⟨args, dest⟩ := sequential_steps base calls (segment calls 26 2)
    (counterUpdate (withKey s)) (prepared s) 26 (sha_args_seq calls)
    (show 26+2 ≤ 46 by decide) (segment_identity calls 26 2) atArgs counterLoaded argsRun keyRunning
  exact ⟨wrapper_steps_trans head (wrapper_steps_trans keys (wrapper_steps_trans update args)),dest⟩

end Discv5.Random.ARM64
