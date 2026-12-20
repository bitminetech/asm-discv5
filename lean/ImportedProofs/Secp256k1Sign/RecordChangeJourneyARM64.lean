import ImportedProofs.Secp256k1Sign.RecordChangeJourney
import ImportedProofs.Secp256k1Sign.RecordChangeTailTraceARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Baseline (Address)

open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 45000
set_option maxHeartbeats 3800000
attribute [local irreducible] RecordBuild.reference

def journey (s t v q rollback doneState last : State) (ep : Bool) : Journey State :=
  ⟨prefixState s t v ep,signs (afterSetter ep v) q,checked q,rollbackState rollback,
    emitState q doneState,last⟩

theorem journey_public {s u : State} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    (h : SameCall s u) (back : (addresses s).back = (addresses u).back)
    (release : Release x req sk other)
    {left right : Journey State}
    (one : left.Valid (Positioned (addresses s) x req sk) req.endpoint (route x req sk))
    (two : right.Valid (Positioned (addresses u) x req other) req.endpoint (route x req other)) :
    observations left.atBlock (path req.endpoint (route x req sk)) =
    observations right.atBlock (path req.endpoint (route x req other)) := by
  rw [← h.addresses_eq back] at two
  exact observations_public _ _ release (all_positions one) (all_positions two)

end Discv5.RecordChange.ARM64
