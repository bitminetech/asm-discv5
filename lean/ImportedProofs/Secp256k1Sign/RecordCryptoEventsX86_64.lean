import ImportedProofs.Secp256k1Sign.RecordHelperEventsX86_64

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


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : Cpu} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}

open Crypto.X86_64 (ReportedAccess)
def reported (e : Event) := ReportedAccess e.1 e.2.1 e.2.2

theorem Front.digest_access {link a i v e c}
    (h : Front l link scope a i x sk s t u v e c)
    (rights : ScopedAuthority scope a) : Allowed scope (e.digest.map reported) := by
  obtain ⟨child,run,seen⟩ := h.digestRun
  rw [seen]
  apply EventsSafe.allowed
  intro event hit
  obtain ⟨safe,read,write⟩ := (_root_.X86_64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ _ _
    run.entry run.run).2 event hit
  exact ⟨fun q access => rights.read q (read q access),fun q access => rights.write q (write q access),safe.2.2⟩

def cryptoEvents : Option ContinuationEvents → List AccessEvent
  | none => []
  | some (e,sign,_,_) => e.digest.map reported ++ sign.map reported

theorem Execution.crypto {link a tick trace history more} {env : Environment scope}
    (h : Execution l link a s x sk env tick t trace history more)
    (rights : ScopedAuthority scope a) : Allowed scope (cryptoEvents more) := by
  cases h with
  | decline => simp [Allowed,cryptoEvents]
  | signed front sign _ _ _ _ =>
    exact (front.digest_access rights).append (EventsSafe.allowed (observe := reported) sign.2.2.2.2)

end Discv5.RecordBuild.X86_64
