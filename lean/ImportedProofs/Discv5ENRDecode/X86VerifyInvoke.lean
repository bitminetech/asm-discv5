import ImportedProofs.Discv5ENRDecode.X86VerifyEntry

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

open Discv5.IDVerify.X86_64 (VerifierResident verifierRegion verifier_resident_after_frame
  native_input hash_digest_octets)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)
variable {child : Authority} {trace : List Event} {back : Val}

structure VerifyRun (p : Val) (a : Authority) (t u : Cpu) (events : List Event) : Prop where
  path : LinkedReplay (fullFamily p) a t events u
  entry : Discv5.Imported.Secp256k1Verify.X86_64.Entry t a
  rights : ScopedAuthority (Discv5.Imported.Secp256k1Verify.X86_64.scope t) a
  curve : Discv5.Imported.Secp256k1Verify.X86_64.CurveConstants t
  field : Discv5.Imported.Secp256k1Verify.X86_64.FieldConstants t
  aligned : t.rip.toNat % 8 = 0
  result : Discv5.Imported.Secp256k1Verify.X86_64.NativeResult t u
  bound : events.length ≤ Discv5.Imported.Secp256k1Verify.X86_64.acceptedBound
  first : ∀ e ∈ events, e.1 ≠ returnPC t
  accesses : ∀ e ∈ events, CallAccess (Discv5.Imported.Secp256k1Verify.X86_64.scope t) (ReportedAccess e.1 e.2.1 e.2.2)

theorem VerifyBoundary.invoke (b : VerifyBoundary p back s t)
    (place : VerifyPlacement p s a) (resident : VerifierResident p t.mem)
    (aligned : (callSlot s).toNat % 16 = 8)
    (target : canonical back = true) (external : ¬(verifierRegion p).Contains back) :
    ∃ u events, VerifyRun p a t u events := by
  obtain ⟨entry, rights, curve, field⟩ := b.entry place resident aligned target external
  let c : Discv5.Imported.Secp256k1Verify.X86_64.Call p := ⟨t, a, b.ip, entry, rights, curve, field, place.align⟩
  have proof : Crypto.HMACSHA256.BorrowedNative.Complete Discv5.Imported.Secp256k1Verify.X86_64.specification :=
    _root_.X86_64.crypto_secp256k1_verify.equal.referenceAndSafety
  obtain ⟨u, events, run, bound, result, grants⟩ := proof (base := p) c (noPeer (Discv5.Imported.Secp256k1Verify.X86_64.scope t))
  change Discv5.Imported.Secp256k1Verify.X86_64.NativeRun c (noPeer (Discv5.Imported.Secp256k1Verify.X86_64.scope t)) events u at run
  exact ⟨u, events, noPeer_replay run.1, entry, rights, curve, field, by rw [b.ip]; exact place.align, result, bound, run.2.2,
    fun e he => grants e he _ (.head _)⟩

end Discv5.ENRDecode.X86_64
