import ImportedProofs.Secp256k1Sign.RecordSiteCoverageARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : State} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}

open Discv5.Hash.ARM64 (saveTrace returnTrace linear pairAccess)

theorem incoming_covered (before : BeforeAssets l s) (h : Started l x sk s) :
    BlockCovered s.pc (statePtr s) (workPtr s) (incoming l s) := by
  rw [incoming_view before h]
  apply BlockCovered.append
  · have sp : s.sp - 96#64 = workPtr s + 2112#64 := by unfold workPtr;bv_omega
    simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,covered_self,extent,
      saveTrace,linear,Hash.ARM64.observation,pairAccess,sp,BitVec.add_assoc]
  · simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,
      observation,BitVec.add_assoc]

theorem ReturnPath.covered (h : ReturnPath s x sk t) :
    BlockCovered s.pc (statePtr s) (workPtr s) (decodedEvents leave t) := by
  rw [exit_observations h.access]
  have pc := h.point.pc
  have stack := h.point.stack
  simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,pc,stack,
    returnTrace,linear,Hash.ARM64.observation,pairAccess,BitVec.add_assoc,
    instructionObservation,dataAccesses,Crypto.P256.ModPow.ARM64.address]

end Discv5.RecordBuild.ARM64
