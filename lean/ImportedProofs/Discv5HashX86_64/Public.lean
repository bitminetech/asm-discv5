import ImportedProofs.Discv5HashX86_64.Scheduled

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment SameContext same_call_events read64_write64)
open Crypto.Keccak256.X86_64 (SamePublicCall call_public)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

structure SamePublic (s t : Cpu) : Prop where
  source : s.regs.get .rdi = t.regs.get .rdi
  digest : s.regs.get .rdx = t.regs.get .rdx
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  selector : s.regs.get .rcx = t.regs.get .rcx

theorem same_child_trace {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s t left right : Cpu} {n : Nat} {x y : List Event} (publicInputs : SamePublic s t)
    (leftReady : Prepared base shaWord keccakWord s left n)
    (rightReady : Prepared base shaWord keccakWord t right n)
    (xTrace : PublicDigestTrace base sha keccak left (messageAt s n) x)
    (yTrace : PublicDigestTrace base sha keccak right (messageAt t n) y) : x = y := by
  have frame : localBase s = localBase t := by simp only [localBase, publicInputs.stack]
  have stack : left.regs.get .rsp = right.regs.get .rsp :=
    leftReady.stack.trans (frame.trans rightReady.stack.symm)
  have input : left.regs.get .rdi = right.regs.get .rdi :=
    leftReady.input.trans (frame.trans rightReady.input.symm)
  have output : left.regs.get .rsi = right.regs.get .rsi :=
    leftReady.output.trans (publicInputs.digest.trans rightReady.output.symm)
  have choice : selector left = selector right :=
    leftReady.choice.trans (publicInputs.selector.trans rightReady.choice.symm)
  cases xTrace with
  | sha select =>
    cases yTrace with
    | sha _ =>
      apply same_call_events
      refine ⟨?_, ?_, ?_, ?_, rfl, (message_size s n).trans (message_size t n).symm⟩
      · simpa only [shaEntry, Regs.get_set_ne _ .rsp .rdi _ (by decide)] using input
      · simpa only [shaEntry, Regs.get_set_ne _ .rsp .rsi _ (by decide)] using output
      · simp only [shaEntry, Regs.get_set_same, stack]
      · simp only [shaEntry, Regs.get_set_same, read64_write64]
    | keccak selectRight _ => exact (selectRight (choice.symm.trans select)).elim
  | keccak select entryLeft =>
    cases yTrace with
    | sha selectRight => exact (select (choice.trans selectRight)).elim
    | keccak _ entryRight =>
      apply call_public round_decoded _ _ _ _ entryLeft.call entryRight.call
      · refine ⟨?_, ?_, ?_, ?_, rfl, (message_size s n).trans (message_size t n).symm⟩
        · simp only [keccakEntry, Regs.get_set_same, stack]
        · simpa only [keccakEntry, Regs.get_set_ne _ .rsp .rdi _ (by decide)] using input
        · simpa only [keccakEntry, Regs.get_set_ne _ .rsp .rsi _ (by decide)] using output
        · simp only [keccakEntry, Regs.get_set_same, read64_write64]
      · exact entryLeft.apart
      · exact entryRight.apart
      · exact entryLeft.link
      · exact entryRight.link

theorem scheduled_public_trace {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s t : Cpu} {n : Nat} {leftAuthority rightAuthority : Authority}
    (leftEntry : Entry base sha keccak shaWord keccakWord s n leftAuthority)
    (rightEntry : Entry base sha keccak shaWord keccakWord t n rightAuthority)
    (publicInputs : SamePublic s t)
    (leftEnv : Environment (scope s n base sha keccak)) (rightEnv : Environment (scope t n base sha keccak))
    (leftTick rightTick : Nat) :
    let first := prefixEvents base sha keccak s n
    let last := suffixEvents base (localBase s) (s.regs.get .rsp) (s.regs.get .rcx)
    ∃ leftPrep rightPrep leftIn rightIn leftMid rightMid leftOut rightOut child,
      LocalSchedule base leftEnv leftTick s first leftIn ∧
      LocalSchedule base rightEnv rightTick t first rightIn ∧
      DigestExecution base sha keccak leftPrep (messageAt s n) leftEnv (leftTick+first.length)
        leftIn.mem leftMid child ∧
      DigestExecution base sha keccak rightPrep (messageAt t n) rightEnv (rightTick+first.length)
        rightIn.mem rightMid child ∧
      LocalSchedule base leftEnv (leftTick+first.length+child.length) leftMid last leftOut ∧
      LocalSchedule base rightEnv (rightTick+first.length+child.length) rightMid last rightOut ∧
      leftOut.rip = rightOut.rip ∧ leftOut.regs.get .rsp = rightOut.regs.get .rsp ∧
      ScheduledResult s leftOut n ∧ ScheduledResult t rightOut n := by
  obtain ⟨lPrep,lIn,lMid,lOut,x,lReady,lTrace,lPrefix,lRun,lSuffix,_,lResult⟩ :=
    scheduled_wrapper leftEntry leftEnv leftTick
  obtain ⟨rPrep,rIn,rMid,rOut,y,rReady,rTrace,rPrefix,rRun,rSuffix,_,rResult⟩ :=
    scheduled_wrapper rightEntry rightEnv rightTick
  have frame : localBase s = localBase t := by simp only [localBase, publicInputs.stack]
  have prefixEq : prefixEvents base sha keccak s n = prefixEvents base sha keccak t n := by
    simp only [prefixEvents, frame, publicInputs.source, publicInputs.selector]
  have suffixEq : suffixEvents base (localBase s) (s.regs.get .rsp) (s.regs.get .rcx) =
      suffixEvents base (localBase t) (t.regs.get .rsp) (t.regs.get .rcx) := by
    rw [frame, publicInputs.stack, publicInputs.selector]
  have trace := same_child_trace publicInputs lReady rReady lTrace rTrace
  rw [← prefixEq] at rPrefix rRun rSuffix
  rw [← trace] at rRun rSuffix
  rw [← suffixEq] at rSuffix
  exact ⟨lPrep,rPrep,lIn,rIn,lMid,rMid,lOut,rOut,x,lPrefix,rPrefix,lRun,rRun,lSuffix,rSuffix,
    lResult.link.trans (publicInputs.link.trans rResult.link.symm),
    lResult.stack.trans ((congrArg (· + 8#64) publicInputs.stack).trans rResult.stack.symm),
    lResult,rResult⟩

end Discv5.Hash.X86_64
