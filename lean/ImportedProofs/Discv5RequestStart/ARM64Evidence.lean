import ImportedProofs.Discv5RequestStart.ARM64Disclose
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

structure Links : Prop where
  zero : Equal Zero.ARM64.requirements
  copy : Equal Copy.ARM64.requirements
  message : Equal RequestMessage.ARM64.requirements
  send : Equal SendMessage.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_zero.equal,ARM64.discv5_copy.equal,
    ARM64.discv5_request_message.equal,ARM64.discv5_send_message.equal,
    every_call_linked⟩

def Encoding (w : Wire) (i : Input) :=
  RequestMessage.reference w.id w.kind w.sequence w.distances =
    .ok (MsgFinish.reference w.request.kind w.request.payload) ∧
    Reply.Assembled w.request (w.packet i)

theorem encoded_calls {xs es} (h : Chain (Audit c) xs s es t) :
    ∀ j : Fin 32, (.message j) ∈ xs → Encoding (message l a initial.mem) i := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro j hit
    rcases List.mem_cons.mp hit with eq | later
    · subst_vars
      cases one with
      | message _ data => exact ⟨Wire.encoded _ data.valid,Wire.assembled _ data.valid _⟩
    exact ih j later

structure Settlement (c : Driver l i a code initial) (es : List Event) (v : State) : Prop where
  trace : Chain (ChildSafety c) (script l initial.mem) initial es v
  order : (script l initial.mem).filterMap (emission l initial.mem a i) = deliveries l initial.mem a i
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l initial.mem) → Encoding (message l a initial.mem) i
  outcomes : (deliveries l initial.mem a i).map Emission.result = (reference l a i initial.mem).sent.toList
  finalState : Outcome l a i code initial.mem v.mem

theorem settled (h : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t := by
  obtain ⟨path,result⟩ := h.env.complete.2 _ _ run
  exact ⟨(protection h run).calls,script_order _ _ _ _,encoded_calls path,sent_results _ _ _ _,result.effect⟩


end Discv5.RequestStart.ARM64
