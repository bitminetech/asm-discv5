import ImportedProofs.Secp256k1Sign.RecordChangeJourney
import ImportedProofs.Secp256k1Sign.RecordChangeTailTraceX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordBuild.X86_64 (parent_append)

open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 45000
set_option maxHeartbeats 3800000
attribute [local irreducible] RecordBuild.reference

open Crypto.ChaCha20.X86_64 (execute)

def journey (s t v q rollback doneState last : Cpu) (ep : Bool) : Journey Cpu :=
  ⟨prefixState s t v ep,signs (afterSetter ep v) q,checked q,rollbackState rollback,
    emitState q doneState,last⟩

theorem journey_public {s u : Cpu} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    (h : SameCall s u) (back : (addresses s).back = (addresses u).back)
    (release : Release x req sk other)
    {left right : Journey Cpu}
    (one : left.Valid (Positioned (addresses s)) req.endpoint (route x req sk))
    (two : right.Valid (Positioned (addresses u)) req.endpoint (route x req other)) :
    observations left.atBlock (path req.endpoint (route x req sk)) =
    observations right.atBlock (path req.endpoint (route x req other)) := by
  rw [← h.addresses_eq back] at two
  exact observations_public _ _ release (all_positions one) (all_positions two)

end Discv5.RecordChange.X86_64
