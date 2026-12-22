import ImportedProofs.Discv5ENRDecode.X86VerifyFetch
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

open Discv5.IDVerify.X86_64 (verifierRegion hash_digest_octets)
open Discv5.IDVerify.Supplier.X86_64 (fullFamily)
variable {child : Authority} {trace : List Event} {back : Val}

structure VerifyRun (p : Val) (a : Authority) (t u : Cpu) (events : List Event) : Prop where
  path : LinkedReplay (fullFamily p) a t events u
  entry : Discv5.IDVerify.Supplier.X86_64.Entry t a
  rights : ScopedAuthority (Discv5.IDVerify.Supplier.X86_64.scope t) a
  result : Discv5.IDVerify.Supplier.X86_64.NativeResult t u
  bound : events.length ≤ Discv5.IDVerify.Supplier.X86_64.acceptedBound
  first : ∀ e ∈ events, e.1 ≠ returnPC t
  accesses : ∀ e ∈ events, CallAccess (Discv5.IDVerify.Supplier.X86_64.scope t) (ReportedAccess e.1 e.2.1 e.2.2)

theorem VerifyBoundary.invoke (b : VerifyBoundary p back s t)
    (place : VerifyPlacement p s a) (resident : VerifierResident p s a t.mem)
    (aligned : (callSlot s).toNat % 16 = 8)
    (target : canonical back = true) (external : ¬(verifierRegion p).Contains back) :
    ∃ u events, VerifyRun p a t u events := by
  obtain ⟨entry,rights⟩ := b.entry place resident aligned target external
  obtain ⟨u,ev,path,result,bound,first⟩ := entry.serial rights
  rw [b.ip] at path
  exact ⟨u,ev,path,entry,rights,result,bound,first,replay_access rights path⟩

end Discv5.ENRDecode.X86_64
