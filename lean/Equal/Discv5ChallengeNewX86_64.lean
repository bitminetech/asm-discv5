import ImportedProofs.Discv5ChallengeNew.X86_64.Results

namespace X86_64.discv5_challenge_new

open Discv5.ChallengeNew.X86_64 X86 Crypto.Baseline Crypto.X86_64

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro sha d a s t trace entry done
    obtain ⟨run, _, _, _, _⟩ := done.execution entry
    exact ⟨run.functional entry, run.packet entry⟩
  · intro sha d a s t trace entry done
    obtain ⟨_, _, _, abi, _⟩ := done.execution entry
    exact abi
  · intro sha d a s t trace entry done
    obtain ⟨_, path, events, _, frame⟩ := done.execution entry
    exact ⟨frame, events ▸ path.audit entry⟩
  · intro sha d a s entry
    obtain ⟨out, run, path, returned, _, _, _⟩ := execution_exists entry
    have native := path.serial (tick := 0) entry
    refine ⟨out, run.chunks.flatMap Chunk.publicEvents, ⟨native, returned⟩, ?_⟩
    intro mid head part
    exact ⟨by simpa only [Nat.zero_add] using native.extend entry returned part, fun ret =>
      And.symm (part.return_unique entry native ret returned)⟩
  · intro sha d a s t trace entry done env tick initial initialKeeps
    obtain ⟨run, path, events, abi, _⟩ := done.execution entry
    obtain ⟨final, scheduled, same⟩ := path.schedule entry env tick initial initialKeeps
    have native := scheduled.native entry
    refine ⟨run.chunks, final, scheduled, events, same, abi.with_memory final,
      functional_with_memory entry (run.functional entry) same, ?_⟩
    rw [events] at native
    exact fun _ _ part => native.extend entry done.returned part
  · intro sha d al ar s t u v left right le re same doneL doneR
    obtain ⟨l, _, traceL, abiL, _⟩ := doneL.execution le
    obtain ⟨r, _, traceR, abiR, _⟩ := doneR.execution re
    exact ⟨traceL.symm.trans ((congrArg (List.flatMap Chunk.publicEvents)
      (l.public_chunks same le re r)).trans traceR),
      abiL.1.trans (same.returned.trans abiR.1.symm),
      abiL.2.1.trans ((congrArg (fun reg : Val => reg + 8#64) same.stack).trans abiR.2.1.symm)⟩
  · intro sha d al ar s t u v left right le re same doneL doneR
    obtain ⟨l, _, _, _, _⟩ := doneL.execution le
    obtain ⟨r, _, _, _, _⟩ := doneR.execution re
    exact execution_disclosure le re l r same
  · intro cost sha d al ar s t u v left right le re same doneL doneR
    obtain ⟨l, _, traceL, _, _⟩ := doneL.execution le
    obtain ⟨r, _, traceR, _, _⟩ := doneR.execution re
    rw [modeledTime, modeledTime, doneL.returned, doneR.returned, same.returned, ← traceL, ← traceR,
      l.public_chunks same le re r]
  · intro sha d a s t trace entry done
    obtain ⟨run, path, same, abi, _⟩ := done.execution entry
    exact ⟨run.chunks, path, same, abi.2.2.2.2⟩

end X86_64.discv5_challenge_new
