import ImportedProofs.Secp256k1Sign.RecordChangeJourney
import ImportedProofs.Secp256k1Sign.RecordChangeTailTraceRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  NativeEffects SamePermission applyPeer)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 45000
set_option maxHeartbeats 3800000
attribute [local irreducible] RecordBuild.reference

def journey (s t v q rollback doneState last : CPU) (ep : Bool) : Journey CPU :=
  ⟨prefixState s t v ep,signs (afterSetter ep v) q,checked q,rollbackState rollback,
    emitState q doneState,last⟩

theorem journey_public {s u : CPU} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    (h : SameCall s u) (back : (addresses s).back = (addresses u).back)
    (release : Release x req sk other)
    {left right : Journey CPU}
    (one : left.Valid (Positioned (addresses s)) req.endpoint (route x req sk))
    (two : right.Valid (Positioned (addresses u)) req.endpoint (route x req other)) :
    observations (addresses s) left.atBlock (path req.endpoint (route x req sk)) =
    observations (addresses u) right.atBlock (path req.endpoint (route x req other)) := by
  rw [← h.addresses_eq back] at two ⊢
  exact observations_public _ _ release (all_positions one) (all_positions two)

end Discv5.RecordChange.RISCV64
