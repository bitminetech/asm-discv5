import ImportedProofs.Secp256k1Sign.RecordChangeSpanARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self observation)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)

set_option maxRecDepth 46000
set_option maxHeartbeats 6800000

variable {a : Addresses} {s : State} {x : Input} {req : Request} {sk : Vector UInt8 32}

theorem Positioned.covered {b : Block} (h : Positioned a x req sk s b) :
    contained a (observedBlock s b) := by
  have pc := h.pc
  have input := h.inputs
  have access := h.access
  cases b <;> simp only [reads,BlockAccess] at input access
  case enter => exact h.opening
  case exit => exact h.closing
  all_goals rw [observedBlock,block]
  case' select => rw [dispatch_events s a.pc pc access,input.1]
  case' entry => rw [entry_events s access.1 access.2,input]
  case' check => rw [status_events s a.pc false pc]
  case' status => rw [status_events s a.pc true pc]
  case' increment => rw [adjust_events s true access.1 access.2,input]
  case' decrement => rw [adjust_events s false access.1 access.2,input]
  case' join => rw [skip_events]
  case' done => rw [skip_events]
  case' build => rw [show Reg.x20 = Reg.gpr 20 from rfl,move_events]
  case' emit => rw [show Reg.x28 = Reg.gpr 28 from rfl,move_events]
  case' restore => rw [restore_events]
  case' endpoint => rw [endpoint_events]
  case' call c => rw [call_events s a.pc c pc];cases c
  all_goals simp (config := {decide := true}) [contained,inRange,covered_add,covered_self,
    observation,linear,pc,offset,site,BitVec.add_assoc]

end Discv5.RecordChange.ARM64
