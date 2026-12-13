import ImportedProofs.Secp256k1PublicKey.ARM64.Callable
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256 (BorrowedNative)

inductive Platform where
  | linux
  | windows
  | macos

abbrev cpuCallScope (base : Addr) (s : Arm64.State) : BorrowScope where
  shared p := (privateKey s).Contains p ∨ (orderTable base).Contains p ∨
    (generatorXYTable base).Contains p ∨ (generatorZTable base).Contains p ∨
    (Secp256k1PointMul.ARM64.modulus (mulBase base)).Contains p ∨
    (Secp256k1PointMul.ARM64.b3 (mulBase base)).Contains p ∨
    (affineExponent base).Contains p ∨ ∃ i : Image, (text (images base i)).Contains p
  exclusive p := (completeStack s).Contains p ∨ (publicOutput s).Contains p

structure Invocation (base : Addr) where
  state : State
  pc : state.cpu.pc = base
  resources : CallerResources base (cpuCallScope base state.cpu) state
  keyStack : (completeStack state.cpu).Disjoint (privateKey state.cpu)
  keyOutput : (publicOutput state.cpu).Disjoint (privateKey state.cpu)

structure SamePublic {base : Addr} (s t : Invocation base) : Prop where
  control : DispatchPublic s.state.cpu t.state.cpu
  link : s.state.cpu.readReg64 .lr = t.state.cpu.readReg64 .lr

def beforeReturn (s : State) (events : List InstructionObservation) : Prop :=
  ∀ e ∈ events, e.pc ≠ s.cpu.readReg64 .lr

def outcome {base : Addr} (call : Invocation base) (out : State) : Prop :=
  (∃ answer, ScheduledOutcome (cpuCallScope base call.state.cpu) call.state out answer) ∧
  (∀ p, (privateKey call.state.cpu).Contains p → out.cpu.mem.cells p = call.state.cpu.mem.cells p)

def specification (_ : Platform) : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := fun {base} call => BorrowEnvironment (cpuCallScope base call.state.cpu) (fun _ => True)
  Profile := fun _ => Unit
  scope := fun {base} call => cpuCallScope base call.state.cpu
  accesses := fun e => [observedAccessEvent e]
  environmentAccess := fun env tick state => env.event tick state.cpu
  permittedEnvironment := fun env tick state => env.accesses tick state.cpu trivial
  result := outcome
  stepBound := fun _ => Secp256k1PointMul.ARM64.instructionCount + 116752
  scheduled := fun {base} call env events out =>
    ScalarSchedule (base := base) env 0 call.state events out ∧ beforeReturn call.state events
  costed := fun {base} call env _ events out cost =>
    (ScalarSchedule (base := base) env 0 call.state events out ∧ beforeReturn call.state events) ∧
    cost = events.length
  samePublic := SamePublic

end Discv5.Imported.Secp256k1PublicKey.ARM64

namespace ARM64.crypto_secp256k1_public_key

open Discv5.Imported.Secp256k1PublicKey.ARM64

def linuxRequirements := (specification .linux).requirements
def windowsRequirements := (specification .windows).requirements
def macosRequirements := (specification .macos).requirements

end ARM64.crypto_secp256k1_public_key
