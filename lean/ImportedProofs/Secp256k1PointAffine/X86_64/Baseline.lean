import ImportedProofs.Secp256k1PointAffine.X86_64.Bounds
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)

structure Call (base : Val) : Type where
  cpu : Cpu
  authority : Authority
  parent : BorrowScope
  pc : cpu.rip = base
  entry : WrapperEntry cpu authority
  rights : ScopedAuthority parent authority
  loan : ParentBorrow (scope cpu) parent

def Call.environment {base : Val} (call : Call base) := Environment call.parent

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.environment
  Profile := fun _ => Unit
  scope := fun c => c.parent
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c out => Result c.cpu out c.parent
  stepBound _ := Bounds.maxSteps
  scheduled := fun {base} c env events out => LinkedSchedule (familyAt base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (familyAt base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun s t => PublicInputs s.cpu t.cpu

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, run, result, access⟩ := scheduled c.entry c.rights c.loan env 0
    rw [c.pc] at run
    exact ⟨out, nativeTrace c.entry, run, Bounds.trace_bound c.entry, result,
      fun e he act ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _, _⟩ := scheduled a.entry a.rights a.loan envA 0
    obtain ⟨outB, runB, _, _⟩ := scheduled b.entry b.rights b.loan envB 0
    rw [a.pc] at runA
    rw [b.pc, ← native_trace_public a.entry b.entry same] at runB
    exact ⟨outA, outB, nativeTrace a.entry, (nativeTrace a.entry).length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost checked
    exact checked.1

end Discv5.Imported.Secp256k1PointAffine.X86_64

namespace X86_64.crypto_secp256k1_point_affine

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Discv5.Imported.Secp256k1PointAffine.X86_64.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1PointAffine.X86_64.baseline_equal

end X86_64.crypto_secp256k1_point_affine
