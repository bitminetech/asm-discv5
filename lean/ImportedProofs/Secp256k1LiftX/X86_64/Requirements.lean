import ImportedProofs.Secp256k1LiftX.X86_64.PublicReturn

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope CallAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (ParentBorrow)

def firstReturnRequirements : Prop :=
  ∀ {s : Cpu} {a : Authority} {parent : BorrowScope},
    Invocation s a → ScopedAuthority parent a → ParentBorrow (scope s) parent →
    ∀ (env : Environment parent) (tick : Nat),
      ∃ out events,
        LinkedSchedule (family s.rip) a env tick s events out ∧
        (∀ event ∈ events, event.1 ≠ returnPC s) ∧ BorrowedReturn s out parent ∧
        (∀ event ∈ events, CallAccess parent (ReportedAccess event.1 event.2.1 event.2.2)) ∧
        events.length ≤ maxSteps ∧
        ∀ observed stopped, LinkedSchedule (family s.rip) a env tick s observed stopped →
          observed <+: events ∧ (stopped.rip = returnPC s → observed = events ∧ stopped = out)

def publicReturnRequirements : Prop :=
  ∀ {s t : Cpu} {a b : Authority} {regionS regionT : BorrowScope},
    PublicInputs s t → Invocation s a → Invocation t b →
    ScopedAuthority regionS a → ScopedAuthority regionT b →
    ParentBorrow (scope s) regionS → ParentBorrow (scope t) regionT →
    ∀ (envS : Environment regionS) (envT : Environment regionT) (tickS tickT : Nat),
      ∃ events outS outT cost,
        LinkedSchedule (family s.rip) a envS tickS s events outS ∧
        LinkedSchedule (family t.rip) b envT tickT t events outT ∧
        outS.rip = returnPC s ∧ outT.rip = returnPC t ∧ cost = events.length ∧ cost ≤ maxSteps ∧
        (∀ observed out, LinkedSchedule (family s.rip) a envS tickS s observed out →
          observed <+: events ∧ (out.rip = returnPC s → observed = events ∧ out = outS)) ∧
        (∀ observed out, LinkedSchedule (family t.rip) b envT tickT t observed out →
          observed <+: events ∧ (out.rip = returnPC t → observed = events ∧ out = outT))

theorem bounded_first_return : firstReturnRequirements := by
  intro s a parent entry rights loan env tick
  obtain ⟨out, events, run, first, result, access⟩ := entry.scheduled_return rights loan env tick
  obtain ⟨_, _, _, _, _, _, _, _, cost, bound, prefixes, _⟩ :=
    (PublicInputs.refl s).scheduled entry entry rights rights loan loan env env tick tick
  obtain ⟨same, _⟩ := (prefixes events out run).2 result.pc
  exact ⟨out, events, run, first, result, access, same ▸ cost ▸ bound,
    fun _ _ interrupted => schedule_prefix entry.image entry.returnOutside run result.pc interrupted⟩

theorem shared_public_return : publicReturnRequirements := by
  intro s t a b regionS regionT same entry peer rightsS rightsT loanS loanT envS envT tickS tickT
  exact same.scheduled entry peer rightsS rightsT loanS loanT envS envT tickS tickT

end Discv5.Imported.Secp256k1LiftX.X86_64
