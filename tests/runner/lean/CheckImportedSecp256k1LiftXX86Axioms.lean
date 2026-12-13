import ImportedProofs.Secp256k1LiftX.X86_64.Baseline
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command
open X86
open Crypto.Baseline (Authority BorrowScope CallAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (ParentBorrow)
open Discv5.Imported.Secp256k1LiftX.X86_64

private def expectedFirstReturn : Prop :=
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

private def expectedPublicReturn : Prop :=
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

private def expectedStack : Prop :=
  ∀ {s : Cpu} {a : Authority} {parent : BorrowScope},
    Invocation s a → ScopedAuthority parent a → ParentBorrow (scope s) parent →
    ∀ (env : Environment parent) (tick : Nat) (observed : List Event) (out : Cpu),
      LinkedSchedule (family s.rip) a env tick s observed out →
      (∃ depth ≤ 440, out.regs.get .rsp = s.regs.get .rsp + 8#64 - BitVec.ofNat 64 depth) ∧
      (out.rip ≠ returnPC s → ∃ reserved ≤ 432, out.regs.get .rsp = s.regs.get .rsp - BitVec.ofNat 64 reserved)

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let expectedBaseline := mkApp2 (mkConst ``And) (mkConst ``expectedFirstReturn)
    (mkApp2 (mkConst ``And) (mkConst ``expectedPublicReturn) (mkConst ``expectedStack))
  for (proofName, moduleName, expectedType) in [
    (``baseline, `ImportedProofs.Secp256k1LiftX.X86_64.Baseline, expectedBaseline),
    (``bounded_first_return, `ImportedProofs.Secp256k1LiftX.X86_64.Requirements, mkConst ``expectedFirstReturn),
    (``shared_public_return, `ImportedProofs.Secp256k1LiftX.X86_64.Requirements, mkConst ``expectedPublicReturn),
    (``native_stack, `ImportedProofs.Secp256k1LiftX.X86_64.StackSafety, mkConst ``expectedStack)] do
    let some (.thmInfo proof) := env.find? proofName
      | throwError "Missing theorem {proofName}"
    unless env.getModuleIdxFor? proofName == env.getModuleIdx? moduleName do
      throwError "Unexpected theorem provider for {proofName}"
    unless ← liftTermElabM (Meta.withTransparency .all (Meta.isDefEq proof.type expectedType)) do
      throwError "Unexpected theorem type for {proofName}"
    logInfo m!"TYPE PASS {proofName}"
    let axioms ← collectAxioms proofName
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {proofName}: {forbidden}"
    logInfo m!"AXIOMS PASS {proofName}: {axioms}"
