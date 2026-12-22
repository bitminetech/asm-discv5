import ImportedProofs.Secp256k1Sign.WhoPlainScopeARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

variable {K : HandshakePlan} {H : AuthPlan} {idx : Fin 32}
    {pt : Vector UInt8 33} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}

def KdfStates.localEvents (w : KdfStates) (l : LinkLayout) (t : State) :=
  identityEvents l t w.first w.second ++ [decodedEvents (block l (.test .derived)) w.out]

def AuthStates.localEvents (w : AuthStates) (l : LinkLayout) (t : State) :=
  invokeEvents l .sign t ++ [decodedEvents (block l (.test .signed)) w.out]

theorem KdfPath.inside {w : KdfStates} (a : KdfPath l K s i idx pt t w) :
    ARM64.bounded s i (w.localEvents l t) := by
  obtain ⟨_,_,run⟩ := a.run
  rw [KdfStates.localEvents,bounded_append,derived_events,run.result.pc,a.copies.copies.derive.back]
  refine ⟨a.copies.inside,?_⟩
  simp (config := {decide := true}) [ARM64.bounded,contained,covered_add,observation]

theorem AuthPath.inside {w : AuthStates} (a : AuthPath l H s i idx pt keys t w) :
    ARM64.bounded s i (w.localEvents l t) := by
  rw [AuthStates.localEvents,bounded_append,signed_events,a.returned.pc,a.site.call.back]
  refine ⟨(plain_sign l).inside a.site.ip,?_⟩
  simp (config := {decide := true}) [ARM64.bounded,contained,covered_add,observation]

end Discv5.OnWhoareyou.ARM64
