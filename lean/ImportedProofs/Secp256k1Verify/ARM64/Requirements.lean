import ImportedProofs.Secp256k1Verify.ARM64.Public

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Word) where
  cpu : Arm64.State
  fpcr : BitVec 32
  placement : cpu.pc = base
  entry : Entry cpu
  constants : CurveConstants cpu

abbrev Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scope c.cpu) (fun _ => True)

def Call.completedSchedule {base : Word} (call : Call base) (env : call.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  ScalarSchedule (base := base) env 0 ⟨call.cpu, call.fpcr⟩ events out ∧
    out.cpu.pc = call.cpu.readReg64 .lr ∧
    ∀ e ∈ events, e.pc ≠ call.cpu.readReg64 .lr

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun call => scope call.cpu
  accesses := fun e => [observedAccessEvent e]
  environmentAccess := fun env => fun tick state => env.event tick state.cpu
  permittedEnvironment := fun env tick state => env.accesses tick state.cpu trivial
  result := fun call out => ScheduledResult call.cpu out.cpu ∧ out.fpcr = call.fpcr
  stepBound := fun _ => instructionBound
  scheduled := Call.completedSchedule
  costed := fun call env _ events out cost =>
    call.completedSchedule env events out ∧ cost = events.length
  samePublic := fun a b => WrapperPublic a.cpu b.cpu

end Discv5.Imported.Secp256k1Verify.ARM64

namespace ARM64.crypto_secp256k1_verify

def requirements := Discv5.Imported.Secp256k1Verify.ARM64.specification.requirements

end ARM64.crypto_secp256k1_verify
