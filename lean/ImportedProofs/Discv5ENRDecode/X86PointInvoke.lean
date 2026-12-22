import ImportedProofs.Discv5ENRDecode.X86VerifyFetch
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

structure PointRun (p : Val) (a : Authority) (t u : Cpu) (events : List Event) : Prop where
  path : LinkedReplay (pointFamily p) a t events u
  entry : Expand.Entry t a
  rights : ScopedAuthority (Expand.scope t) a
  result : Expand.Published t u
  bound : events.length ≤ Expand.maxSteps
  first : ∀ e ∈ events, e.1 ≠ returnPC t
  accesses : ∀ e ∈ events, CallAccess (Expand.scope t) (ReportedAccess e.1 e.2.1 e.2.2)

theorem PointBoundary.invoke {back : Val} (b : PointBoundary p back s t)
    (place : PointPlacement p s a) (img : PointImage p t) (aligned : (callSlot s).toNat % 16 = 8)
    (target : canonical back = true) (external : ¬(pointRegion p).Contains back) :
    ∃ u events, PointRun p a t u events := by
  have entry := b.entry place img aligned target external
  have rights : ScopedAuthority (Expand.scope t) a := by rw [b.scope]; exact place.rights
  obtain ⟨out,ev,path,result,bound,first⟩ := entry.serial
  have access := replay_access rights path
  rw [b.start] at path
  exact ⟨out,ev,path,entry,rights,result,bound,first,access⟩

end Discv5.ENRDecode.X86_64
