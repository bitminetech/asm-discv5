import ImportedProofs.Secp256k1Decompress.X86_64.WrapperPublic
import ImportedProofs.Secp256k1Decompress.X86_64.Serial
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  entry : Entry cpu authority
  rights : ScopedAuthority (scope cpu) authority

def Call.environment {base : Val} (call : Call base) := Environment (scope call.cpu)

def NativeRun {base : Val} (c : Call base) (env : c.environment) (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
    out.rip = Secp256k1LiftX.X86_64.returnPC c.cpu ∧
    (∀ e ∈ events, e.1 ≠ Secp256k1LiftX.X86_64.returnPC c.cpu)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.environment
  Profile := fun _ => Unit
  scope := fun c => scope c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c out => Result c.cpu out
  stepBound _ := maxSteps
  scheduled := NativeRun
  costed := fun c env _ events out cost => NativeRun c env events out ∧ cost = events.length
  samePublic := fun s t => SamePublic s.cpu t.cpu

end Discv5.Imported.Secp256k1Decompress.X86_64

namespace X86_64.crypto_secp256k1_decompress

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Discv5.Imported.Secp256k1Decompress.X86_64.specification.requirements

end X86_64.crypto_secp256k1_decompress
