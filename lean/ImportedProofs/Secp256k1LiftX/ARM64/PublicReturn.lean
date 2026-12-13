import ImportedProofs.Secp256k1LiftX.ARM64.PublicSuccess
import ImportedProofs.Secp256k1LiftX.ARM64.Determinism

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)

private theorem WrapperPublic.common_schedule {s t : State} (shared : WrapperPublic s t)
    (hs : LiftEntry s) (ht : LiftEntry t)
    (envS : BorrowEnvironment (wrapperScope s) (fun _ => True))
    (envT : BorrowEnvironment (wrapperScope t) (fun _ => True)) (tickS tickT : Nat) :
    ∃ events outS outT instructions,
      LinkedSchedule (images s.pc) envS tickS s events outS ∧
      LinkedSchedule (images t.pc) envT tickT t events outT ∧
      outS.pc = s.readReg64 .lr ∧ outT.pc = t.readReg64 .lr ∧ instructions = events.length := by
  cases outcome : liftX (originalTag s).toNat (originalX s) with
  | some point => exact shared.accepted_schedule hs ht outcome envS envT tickS tickT
  | none =>
    by_cases tag : originalTag s = 2#8 ∨ originalTag s = 3#8
    · by_cases valid : originalX s < prime
      · have tagNumber : (originalTag s).toNat = 2 ∨ (originalTag s).toNat = 3 := by
          rcases tag with two | three
          · exact .inl (congrArg BitVec.toNat two)
          · exact .inr (congrArg BitVec.toNat three)
        have nonsquare : rootCandidate (originalX s) ^ 2 % prime ≠ rhs (originalX s) := by
          intro agrees
          simp only [liftX, if_pos (And.intro tagNumber valid), if_pos agrees] at outcome
          contradiction
        exact shared.nonsquare_schedule hs ht tag valid nonsquare envS envT tickS tickT
      · exact shared.rejected_range_schedule hs ht tag (Nat.le_of_not_gt valid) envS envT tickS tickT
    · exact shared.rejected_tag_schedule hs ht
        ⟨fun h => tag (.inl h), fun h => tag (.inr h)⟩ envS envT tickS tickT

/-- Every pair of admitted calls with the same public data has the same
    complete trace and instruction cost. The environment and initial tick
    may differ. Every interrupted execution is a prefix of the common trace. -/
theorem WrapperPublic.first_return_trace {s t : State} (shared : WrapperPublic s t)
    (hs : LiftEntry s) (ht : LiftEntry t)
    (endS : ∀ r, (images s.pc r).fetch (s.readReg64 .lr) = none)
    (endT : ∀ r, (images t.pc r).fetch (t.readReg64 .lr) = none)
    (envS : BorrowEnvironment (wrapperScope s) (fun _ => True))
    (envT : BorrowEnvironment (wrapperScope t) (fun _ => True)) (tickS tickT : Nat) :
    ∃ events outS outT instructions,
      LinkedSchedule (images s.pc) envS tickS s events outS ∧
      LinkedSchedule (images t.pc) envT tickT t events outT ∧
      outS.pc = s.readReg64 .lr ∧ outT.pc = t.readReg64 .lr ∧
      instructions = events.length ∧ instructions ≤ 120000 ∧
      (∀ observed out, LinkedSchedule (images s.pc) envS tickS s observed out →
        observed <+: events ∧ (out.pc = s.readReg64 .lr → observed = events)) ∧
      (∀ observed out, LinkedSchedule (images t.pc) envT tickT t observed out →
        observed <+: events ∧ (out.pc = t.readReg64 .lr → observed = events)) := by
  obtain ⟨events, a, b, count, left, right, lpc, rpc, steps⟩ :=
    shared.common_schedule hs ht envS envT tickS tickT
  obtain ⟨reference, refOut, run, bound, _, _, pc, _⟩ := first_return_contract hs endS envS tickS
  have cost := (first_return_unique left run lpc pc endS).1
  refine ⟨events, a, b, count, left, right, lpc, rpc, steps, ?_, ?_, ?_⟩
  · rwa [steps, cost]
  · intro observed out interrupted
    exact ⟨scheduled_trace_prefix left lpc endS interrupted,
      fun done => (first_return_unique interrupted left done lpc endS).1⟩
  · intro observed out interrupted
    exact ⟨scheduled_trace_prefix right rpc endT interrupted,
      fun done => (first_return_unique interrupted right done rpc endT).1⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
