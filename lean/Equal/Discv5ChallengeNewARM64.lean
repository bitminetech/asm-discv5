import Requirements.Discv5ChallengeNewARM64
import ImportedProofs.Discv5ChallengeNew.ARM64.Public

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported

theorem Completed.stages {s t : State} {sha calls events} (entry : Entry s sha calls)
    (done : Completed s t events) : CallStages s t events ∧ TraceVerified s sha events := by
  obtain ⟨u, trace, valid, grants⟩ := serial_stages entry
  obtain ⟨traceEq, resultEq⟩ := done.run.first_return_trace valid.path done.returned valid.ip
    done.first (grants.no_early_return entry)
  subst trace u
  exact ⟨valid, grants⟩

end Discv5.ChallengeNew.ARM64

namespace ARM64.discv5_challenge_new

open Discv5.ChallengeNew.ARM64 Arm64 Crypto.ARM64.Imported

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro _ _ _ _ _ entry done
    exact ⟨serial_functional entry (done.stages entry).1,
      serial_packet entry (done.stages entry).1⟩
  · intro _ _ _ _ _ entry done
    exact ⟨done.returned, (done.stages entry).1.abi⟩
  · intro _ _ _ _ _ entry done
    have facts := done.stages entry
    exact ⟨facts.1.frame, facts.2.access⟩
  · intro _ _ _ entry
    obtain ⟨t, events, stage, verified, nativeStop⟩ := first_return entry
    have before := verified.no_early_return entry
    exact ⟨t, events, ⟨stage.path, stage.ip, stage.running, before⟩, nativeStop,
      fun _ run ret => stage.path.first_return_state stage.ip before run ret⟩
  · intro _ _ s t _ entry done env tick actual n cut cpu mem
    have facts := done.stages entry
    obtain ⟨mid, next, out, head, tail, scheduledHead, midCPU, midMem, scheduledTail, outCPU, outMem⟩ :=
      challenge_schedule_cut facts.1 facts.2 env tick n cut cpu mem
    exact ⟨mid, next, out, head, tail, scheduledHead, midCPU, midMem, scheduledTail, outCPU, outMem,
      (congrArg State.pc outCPU).symm.trans done.returned,
      modeled_abi_of_projection actual s t out cpu outCPU facts.1.abi,
      Functional.transfer entry (serial_functional entry facts.1) outMem⟩
  · intro _ _ _ _ _ _ _ _ entryL entryR same doneL doneR
    have factsL := doneL.stages entryL
    have factsR := doneR.stages entryR
    exact challenge_public same entryL entryR factsL.1 factsR.1 factsL.2 factsR.2
  · intro _ _ _ _ _ _ _ _ entryL entryR same doneL doneR
    exact serial_disclosure entryL entryR (doneL.stages entryL).1 (doneR.stages entryR).1 same
  · intro cost _ _ _ _ _ _ _ _ entryL entryR same doneL doneR
    have factsL := doneL.stages entryL
    have factsR := doneR.stages entryR
    obtain ⟨trace, ret⟩ := challenge_public same entryL entryR factsL.1 factsR.1 factsL.2 factsR.2
    simp only [modeledTime, trace, ret]
  · intro _ _ _ _ _ entry done
    exact ⟨done.run, done.run.platform done.live, (done.stages entry).2.sites, wrapper_unhooked _⟩

end ARM64.discv5_challenge_new
