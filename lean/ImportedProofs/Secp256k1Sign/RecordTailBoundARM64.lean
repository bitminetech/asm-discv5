import ImportedProofs.Secp256k1Sign.RecordPayloadBoundARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


def tailCalls : Option TailEvents → Nat
  | none => 0
  | some e => e.header.length + e.signatureBytes.length + e.body.length + e.publish.length

theorem Publication.bound {l x sig v out events}
    (h : Publication l x sig v out events) :
    events.length ≤ 1504 := by
  cases h with
  | reject _ => exact Nat.zero_le _
  | release small copy =>
    have steps := copy.steps
    omega

theorem RecordTail.bound {l base state work x sk before s out e}
    (h : RecordTail l base state work x sk before s out e) :
    tailCalls e ≤ 3089 := by
  cases h with
  | failed => exact Nat.zero_le _
  | built _ run _ pub =>
    have published := pub.bound
    have head := run.header.done.bound
    have bytes := run.sealedRun.called.done.bound
    rw [run.sealedRun.called.pos.size,show (64#64).toNat = 64 from rfl] at bytes
    have small := run.sealedRun.fits
    have steps := run.copy.transfer.steps
    simp only [tailCalls]
    omega

end Discv5.RecordBuild.ARM64
