import ImportedProofs.Secp256k1Verify.RISCV64.Serial
import ImportedProofs.Secp256k1Verify.RISCV64.UserReject

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (AccessEvent)
open Crypto.HMACSHA256 (BorrowedNative)
open Discv5.Reseed.RISCV64 (nativeObservation)
open Crypto.RISCV64 (memoryEvent)

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  link : s.reg 1 = t.reg 1
  key : s.reg 10 = t.reg 10
  hash : s.reg 11 = t.reg 11
  signature : s.reg 12 = t.reg 12
  output : s.reg 13 = t.reg 13
  tag : inputTag s = inputTag t
  coordinate : inputX s = inputX t
  digest : hashValue s = hashValue t
  signatureR : rValue s = rValue t
  signatureS : sValue s = sValue t

structure VerifyCall (base : Addr) extends Call base where
  constants : CurveConstants cpu

structure UserResult (s t : CPU) : Prop where
  result : NativeResult s t
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4

def specification : BorrowedNative where
  State := CPU
  Event := List Crypto.RISCV64.Access
  Call := VerifyCall
  Environment := fun c => Environment c.toCall
  Profile := fun _ => Unit
  scope := fun c => scope c.cpu
  accesses := fun e => (e.flatMap nativeObservation).map memoryEvent
  environmentAccess := fun env i _ => peerAccess env i
  permittedEnvironment := fun env i _ => peer_permitted env i
  result := fun c out => UserResult c.cpu out
  stepBound := fun _ => acceptedBound
  scheduled := fun c => NativeRun c.toCall
  costed := fun c env _ events out cost => NativeRun c.toCall env events out ∧ cost = events.length
  samePublic := fun s t => SamePublic s.cpu t.cpu

end Discv5.Imported.Secp256k1Verify.RISCV64

namespace RISCV64.crypto_secp256k1_verify

def requirements := Discv5.Imported.Secp256k1Verify.RISCV64.specification.requirements

end RISCV64.crypto_secp256k1_verify
