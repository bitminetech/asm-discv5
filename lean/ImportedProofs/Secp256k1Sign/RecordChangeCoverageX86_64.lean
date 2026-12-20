import ImportedProofs.Secp256k1Sign.RecordChangeSpanX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64 (Covered covered_add covered_self parent_append popTrace popped_view)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution)
set_option maxRecDepth 46000
set_option maxHeartbeats 6800000

variable {a : Addresses} {s : Cpu}

theorem Positioned.covered {b : Block} (h : Positioned a s b) :
    contained a (observedBlock s b) := by
  have pc := h.pc
  have input := h.inputs
  have access := h.access
  cases b <;> simp only [reads] at input access
  case enter => exact h.opening
  case exit => exact h.closing
  all_goals rw [observedBlock,block]
  case' select => rw [dispatch_events s access,input]
  case' entry => rw [entry_events s access,input]
  case' check => rw [status_events s false access]
  case' status => rw [status_events s true access]
  case' increment => rw [adjust_events,input]
  case' decrement => rw [adjust_events,input]
  case' endpoint => rw [endpoint_events s access]
  case' restore => rw [restore_events s access]
  case' call c =>
    rw [call_events,show s.regs.rsp - 8 = a.sp - 64 by
      rw [show s.regs.rsp = a.sp - 56 from h.stack];bv_omega]
    cases c
  all_goals simp (config := {decide := true}) [contained,inRange,covered_add,covered_self,
    parentTrace,pc,offset,site,BitVec.add_assoc,Crypto.Poly1305.X86_64.move,branch,checkStatus,jumpStatus,adjust,compareEvent]
  all_goals exact fun d hit => False.elim (List.not_mem_nil (a := d) hit)

end Discv5.RecordChange.X86_64
