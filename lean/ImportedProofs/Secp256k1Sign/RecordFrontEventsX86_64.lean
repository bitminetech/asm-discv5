import ImportedProofs.Secp256k1Sign.RecordOpeningX86_64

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


def frontSites (l : LinkLayout) (s t u v : Cpu) :=
  (parentTrace (listArgs .content ++ [branch Envelope.content.edge l]) s,
   parentTrace (bodyArgs ++ [branch Envelope.content.bodyEdge l]) t,
   parentTrace (digestArgs ++ [branch .digest l]) u,
   parentTrace (signArgs ++ [branch .sign l]) v)

theorem Front.sites_public {l link scope scope' a b i j x sk sk' s t u v e c s' t' u' v' e' d}
    (one : Front l link scope a i x sk s t u v e c)
    (two : Front l link scope' b j x sk' s' t' u' v' e' d)
    (same : Public i j x sk sk') : frontSites l s t u v = frontSites l s' t' u' v' := by
  have left := one.contentRun
  have right := two.contentRun
  obtain ⟨_,hashed,_⟩ := one.digestRun
  obtain ⟨_,hashed',_⟩ := two.digestRun
  rw [frontSites,frontSites,list_events _ _ _ left.header.live,list_events _ _ _ right.header.live,
    body_events _ _ _ left.body.live,body_events _ _ _ right.body.live,
    digest_events _ _ left.body.transfer.live,digest_events _ _ right.body.transfer.live,
    sign_events _ _ hashed.live,sign_events _ _ hashed'.live,
    left.header.start,right.header.start,left.header.top,right.header.top,left.body.start,right.body.start,
    left.body.top,right.body.top,left.body.stack,right.body.stack,left.body.pc,right.body.pc,hashed.pc,hashed'.pc,
    hashed.stack,hashed'.stack,same.base,same.work]

end Discv5.RecordBuild.X86_64
