import ImportedProofs.Secp256k1Sign.RecordPayloadBoundX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


def tailCalls : Option TailEvents → Nat
  | none => 0
  | some e => e.header.length + e.signatureBytes.length + e.body.length + e.publish.length

theorem Publication.bound {g base l x sig v out events}
    (h : Publication g l base x sig v out events) :
    events.length ≤ 304 := by
  cases h with
  | reject _ => exact Nat.zero_le _
  | release small copy =>
    have steps := copy.steps
    omega

theorem RecordTail.bound {a b g l base state work x sk before s out e}
    (h : RecordTail a b g l base state work x sk before s out e) :
    tailCalls e ≤ 748 := by
  cases h with
  | failed => exact Nat.zero_le _
  | built _ run pub =>
    have published := pub.bound
    have head := run.header.done.bound
    have bytes := run.sealedRun.called.done.bound
    rw [run.sealedRun.called.pos.size,show (64#64).toNat = 64 from rfl] at bytes
    have small := run.sealedRun.fits
    have steps := run.copy.transfer.steps
    simp only [tailCalls]
    omega

end Discv5.RecordBuild.X86_64
