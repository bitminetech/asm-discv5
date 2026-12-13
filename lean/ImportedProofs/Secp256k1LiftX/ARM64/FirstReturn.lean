import ImportedProofs.Secp256k1LiftX.ARM64.SuccessPath

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister)

private theorem first_return_sites {base target : Word} {s out : State}
    {events : List InstructionObservation}
    (run : LinkedExecution (images base) s events out)
    (outside : ∀ routine, (images base routine).fetch target = none) :
    ∀ e ∈ events, e.pc ≠ target := by
  induction run with
  | nil => simp
  | @step before _ op routine _ _ _ site _ _ later =>
    intro e member
    rcases List.mem_cons.mp member with heq | laterMember
    · subst e
      intro atReturn
      change before.pc = target at atReturn
      rw [atReturn, outside routine] at site
      contradiction
    · exact later e laterMember

/-- Whole serial return from the original public coordinate bytes. The link
    register is the caller continuation, outside the linked instruction images. -/
theorem serial_first_return {s : State} (entry : LiftEntry s)
    (continuation : ∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧
      events.length ≤ 120000 ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = .Running ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ addr, out.mem.perm addr = s.mem.perm addr) ∧
      match liftX (originalTag s).toNat (originalX s) with
      | none => out.readReg64 .x0 = 5#64 ∧ rejectionMemory s out
      | some point => out.readReg64 .x0 = 0#64 ∧ returnedPoint s out = montgomeryPoint point := by
  cases outcome : liftX (originalTag s).toNat (originalX s) with
  | none =>
    obtain ⟨events, out, path, cost, pc, sp, live, code, saved, output⟩ := (rejected_lift entry outcome).execution
    exact ⟨events, out, path, cost, first_return_sites path continuation, pc, sp, live, saved,
      path.keeps_permissions, code, output⟩
  | some point =>
    obtain ⟨events, out, path, cost, pc, sp, live, code, outputs, saved⟩ := (accepted_lift entry point outcome).execution
    exact ⟨events, out, path, cost, first_return_sites path continuation, pc, sp, live, saved,
      path.keeps_permissions, code, outputs⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
