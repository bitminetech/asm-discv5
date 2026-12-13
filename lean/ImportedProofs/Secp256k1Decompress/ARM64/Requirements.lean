import ImportedProofs.Secp256k1Decompress.ARM64.Public
import ImportedProofs.Secp256k1Decompress.ARM64.Scheduled

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure Call (base : Word) where
  cpu : Arm64.State
  placement : cpu.pc = base
  entry : Entry cpu
  inverseExponent : (readLimbs cpu.mem (cpu.pc + 0x1b48#64)).value = Secp256k1PointAffine.inverseExponent
  continuation : ∀ r, (images cpu.pc r).fetch (cpu.readReg64 .lr) = none

abbrev Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scope c.cpu) (fun _ => True)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun call => scope call.cpu
  accesses := fun e => [observedAccessEvent e]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env tick state => env.accesses tick state trivial
  result := fun call out => ScheduledResult call.cpu out
  stepBound := fun _ => 236715
  scheduled := fun {base} call env events out => LinkedSchedule (images base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule (images base) env 0 call.cpu events out ∧ cost = events.length
  samePublic := fun a b => WrapperPublic a.cpu b.cpu

end Discv5.Imported.Secp256k1Decompress.ARM64

namespace ARM64.crypto_secp256k1_decompress

def requirements := Discv5.Imported.Secp256k1Decompress.ARM64.specification.requirements

end ARM64.crypto_secp256k1_decompress
