import ImportedProofs.Discv5RandomARM64.IterationTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word linkState)
open Discv5.ARM64.SHA256 (LinkedCall modelAuthority)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem access_of_subset {small large : BorrowScope} {e : AccessEvent}
    (reads : ∀ p, small.protected p → large.protected p)
    (writes : ∀ p, small.exclusive p → large.exclusive p)
    (safe : CallAccess small e) : CallAccess large e :=
  ⟨fun p h => reads p (safe.1 p h), fun p h => writes p (safe.2.1 p h),safe.2.2⟩

theorem sha_observation_bounds {sha : Word} {s out : State}
    {fpcr : BitVec 32} {events : List InstructionObservation} {borrowed : BorrowScope}
    (key : KeyAccess s) (counter : CounterAccess s) (a : ChildAuthority s sha)
    (live : s.status = .Running)
    (loaded : (Crypto.ARM64.Imported.program sha).CodeLoaded (linkState (prepared s) sha).mem)
    (called : LinkedCall sha (linkState (prepared s) sha) (message s) 64 fpcr out events)
    (protect : ∀ p, (callerImage sha).Contains p → borrowed.protected p)
    (write : ∀ p, (scratch s).Contains p → borrowed.exclusive p) :
    ∀ e ∈ events, CallAccess borrowed (observedAccessEvent e) := by
  let t := linkState (prepared s) sha
  have permissions := child_permissions s sha a key counter live loaded
  obtain ⟨sp, arg0,arg1,_,_,_⟩ := child_setup s sha key
  change t.sp = s.sp at sp
  change t.readReg64 .x0 = s.sp at arg0
  change t.readReg64 .x1 = s.sp + 64#64 at arg1
  have input : callerInput t 64 = stashed s := by simp only [callerInput,arg0,stashed]
  have output : callerOutput t = digest s := by simp only [callerOutput,arg1,digest]
  have stack : callerStack t = shaStack s := by simp only [callerStack,entryStack,sp,shaStack]
  have writes (p : Word) : (shaBorrowScope sha t 64).exclusive p → borrowed.exclusive p := by
    rintro (h|h)
    · rw [output] at h
      exact write p (digest_in_scratch s sha a h)
    · rw [stack] at h
      exact write p (childStack_in_scratch h)
  have reads (p : Word) : (shaBorrowScope sha t 64).protected p → borrowed.protected p := by
    rintro ((h|h)|h)
    · rw [input] at h
      exact .inr (write p (stash_in_scratch s sha a h))
    · exact protect p h
    · exact .inr (writes p h)
  obtain ⟨audit,audited⟩ := called.auditedTrace
  intro e member
  exact access_of_subset reads writes
    (observed_call_access sha t (message s) 64 (modelAuthority t.mem) permissions audit events audited.safe e member)

end Discv5.Random.ARM64
