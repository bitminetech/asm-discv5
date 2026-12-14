import ImportedProofs.Discv5ENRDecode.X86PointEntry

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

def noPeer (scope : BorrowScope) : Environment scope where
  memory _ c := c.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := by simp [Crypto.Baseline.EnvironmentAccess]

theorem noPeer_replay {I : Type} {image : Crypto.X86_64.Linked.Family I} {scope : BorrowScope}
    {tick : Nat} {events : List Event}
    (run : LinkedSchedule image a (noPeer scope) tick t events u) : LinkedReplay image a t events u := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants ih

structure PointRun (p : Val) (a : Authority) (t u : Cpu) (events : List Event) : Prop where
  path : LinkedReplay (pointFamily p) a t events u
  entry : Discv5.Imported.Secp256k1Decompress.X86_64.Entry t a
  rights : ScopedAuthority (Discv5.Imported.Secp256k1Decompress.X86_64.scope t) a
  result : Discv5.Imported.Secp256k1Decompress.X86_64.Result t u
  bound : events.length ≤ Discv5.Imported.Secp256k1Decompress.X86_64.maxSteps
  first : ∀ e ∈ events, e.1 ≠ returnPC t
  accesses : ∀ e ∈ events, CallAccess (Discv5.Imported.Secp256k1Decompress.X86_64.scope t) (ReportedAccess e.1 e.2.1 e.2.2)

theorem PointBoundary.invoke {back : Val} (b : PointBoundary p back s t)
    (place : PointPlacement p s a) (img : PointImage p t) (aligned : (callSlot s).toNat % 16 = 8)
    (target : canonical back = true) (external : ¬(pointRegion p).Contains back) :
    ∃ u events, PointRun p a t u events := by
  have entry := b.entry place img aligned target external
  have rights : ScopedAuthority (Discv5.Imported.Secp256k1Decompress.X86_64.scope t) a := by rw [b.scope]; exact place.rights
  let c : Discv5.Imported.Secp256k1Decompress.X86_64.Call p := ⟨t, a, b.start, entry, rights⟩
  have proof : Crypto.HMACSHA256.BorrowedNative.Complete Discv5.Imported.Secp256k1Decompress.X86_64.specification :=
    _root_.X86_64.crypto_secp256k1_decompress.equal.referenceAndSafety
  obtain ⟨out, events, run, len, result, grants⟩ := proof (base := p) c (noPeer (Discv5.Imported.Secp256k1Decompress.X86_64.scope t))
  change Discv5.Imported.Secp256k1Decompress.X86_64.NativeRun c (noPeer (Discv5.Imported.Secp256k1Decompress.X86_64.scope t)) events out at run
  exact ⟨out, events, noPeer_replay run.1, entry, rights, result, len, run.2.2,
    fun e he => grants e he _ (.head _)⟩

end Discv5.ENRDecode.X86_64
