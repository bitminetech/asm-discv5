import ImportedProofs.Secp256k1Sign.RecordPayloadRunARM64
import ImportedProofs.Secp256k1Sign.RecordMountedARM64

namespace Discv5.RecordBuild.ARM64
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000
open Discv5.Baseline (Address)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

variable {l : LinkLayout} {s : State} {x : Input} {sk : Vector UInt8 32}

open Crypto.HMACSHA256.ARM64 (writeWords_perm writeWords_canRead)

theorem Started.storage (h : Started l x sk s) :
    RecordBuild.Stable (workPtr s) 2032 96 s.mem (sequenceCall l s).mem := by
  rw [h.reached.memory]
  refine ⟨?_,writeWords_perm _ _ _ 12,writeWords_canRead _ _ _ 12⟩
  intro q off
  apply writeWords_outside _ _ _ 12
  by_contra! hit
  apply off
  right
  exact ⟨2112 + (q - (s.sp - 96)).toNat,by omega,by unfold workPtr;bv_omega⟩

variable
  {u : State} {trace : List RLPUInt.ARM64.Access} {history : List RoundEvents}

theorem PayloadRun.storage (run : PayloadRun l x sk s u trace history)
    (room : SignSpace (statePtr s) (workPtr s) 2032) :
    RecordBuild.Stable (workPtr s) 2032 96 s.mem u.mem := by
  have writes := run.outcome.2.2
  cases run with
  | build start =>
    exact (start.storage).trans (widen_local writes room (by intro no;contradiction))

end Discv5.RecordBuild.ARM64
