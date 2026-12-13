import ImportedProofs.Secp256k1PublicKey.X86_64.Callable
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 12000

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Secp256k1PointMul.X86_64 (modulus b3 instructionCount)
open Secp256k1PointAffine.X86_64.Bounds (maxSteps)

inductive Platform where
  | linux
  | windows
  | macos

abbrev callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (scalarArea s).Contains p ∨ (linkArea s).Contains p ∨ (orderArea base).Contains p ∨
    (xyRecord base).Contains p ∨ (zRecord base).Contains p ∨ (modulus (mulBase base)).Contains p ∨
    (b3 (mulBase base)).Contains p ∨ (affineExponent base).Contains p ∨
    ∃ i : Image, (text base i).Contains p
  exclusive p := (fullStack s).Contains p ∨ (outputArea s).Contains p

structure Invocation (base : Val) where
  state : Cpu
  authority : Authority
  resources : CallResources base authority (callScope base state) state
  keyStack : (fullStack state).Disjoint (scalarArea state)
  keyOutput : (outputArea state).Disjoint (scalarArea state)

structure SamePublic {base : Val} (s t : Invocation base) : Prop where
  control : PublicEntry s.state t.state
  validity : validScalar (scalarOf s.state) ↔ validScalar (scalarOf t.state)

def NativeSchedule {base : Val} (call : Invocation base) (env : Environment (callScope base call.state))
    (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (familyAt base) call.authority env 0 call.state events out ∧
  (∀ e ∈ events, e.1 ≠ call.state.mem.readSize .q (call.state.regs.get .rsp))

def outcome {base : Val} (call : Invocation base) (out : Cpu) : Prop :=
  (∃ answer, ScheduledOutcome call.state out answer) ∧ platformState out = platformState call.state ∧
  (∀ p, (callScope base call.state).protected p → ¬ call.authority.writable p → out.mem.read p = call.state.mem.read p) ∧
  (∀ p, (scalarArea call.state).Contains p → out.mem.read p = call.state.mem.read p)

def specification (_ : Platform) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := fun {base} call => Environment (callScope base call.state)
  Profile := fun _ => Unit
  scope := fun {base} call => callScope base call.state
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := outcome
  stepBound := fun _ => instructionCount + maxSteps + 100
  scheduled := NativeSchedule
  costed := fun call env _ events out cost => NativeSchedule call env events out ∧ cost = events.length
  samePublic := SamePublic

end Discv5.Imported.Secp256k1PublicKey.X86_64

namespace X86_64.crypto_secp256k1_public_key

open Discv5.Imported.Secp256k1PublicKey.X86_64

def linuxRequirements := (specification .linux).requirements
def windowsRequirements := (specification .windows).requirements
def macosRequirements := (specification .macos).requirements

end X86_64.crypto_secp256k1_public_key
