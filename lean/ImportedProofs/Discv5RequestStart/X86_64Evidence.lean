import ImportedProofs.Discv5RequestStart.X86_64Disclose
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

structure Links : Prop where
  zero : Equal Zero.X86_64.requirements
  copy : Equal Copy.X86_64.requirements
  message : Equal RequestMessage.X86_64.requirements
  send : Equal SendMessage.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_zero.equal,X86_64.discv5_copy.equal,
    X86_64.discv5_request_message.equal,X86_64.discv5_send_message.equal,
    every_call_site_exact⟩

def Encoding (w : Wire) (i : Input) :=
  RequestMessage.reference w.id w.kind w.sequence w.distances =
    .ok (MsgFinish.reference w.request.kind w.request.payload) ∧
    Reply.Assembled w.request (w.packet i)

theorem encoded_calls {xs es} (h : Chain (Audit auth c) xs s es t) :
    ∀ j : Fin 32, (.message j) ∈ xs → Encoding (message l a (byteView initial.mem)) i := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro j hit
    rcases List.mem_cons.mp hit with eq | later
    · subst_vars
      cases one with
      | message _ data => exact ⟨Wire.encoded _ data.valid,Wire.assembled _ data.valid _⟩
    exact ih j later

structure Settlement (auth : MsgFinish.X86_64.Authority) (c : Driver l i a code initial) (es : List Event) (v : Cpu) : Prop where
  trace : Chain (ChildSafety auth c) (script l (byteView initial.mem)) initial es v
  order : (script l (byteView initial.mem)).filterMap (emission l (byteView initial.mem) a i) = deliveries l (byteView initial.mem) a i
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l (byteView initial.mem)) → Encoding (message l a (byteView initial.mem)) i
  outcomes : (deliveries l (byteView initial.mem) a i).map Emission.result = (reference l a i (byteView initial.mem)).sent.toList
  finalState : Outcome l a i code (byteView initial.mem) (byteView v.mem)

theorem settled (h : Boundary auth c) {es} (run : Execution c es t) :
    Settlement auth c es t := by
  obtain ⟨path,result⟩ := h.env.complete.2 _ _ run
  exact ⟨(protection h run).calls,script_order _ _ _ _,encoded_calls path,sent_results _ _ _ _,result.effect⟩


end Discv5.RequestStart.X86_64
