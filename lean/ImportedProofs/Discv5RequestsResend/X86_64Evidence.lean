import ImportedProofs.Discv5RequestsResend.X86_64Disclose
namespace Discv5.RequestsResend.X86_64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

structure Links : Prop where
  compare : Discv5.Requirements.ByteEqual.X86_64.Expected
  copy : Equal Copy.X86_64.requirements
  message : Equal RequestMessage.X86_64.requirements
  send : Equal SendMessage.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_equal.equal,X86_64.discv5_copy.equal,
    X86_64.discv5_request_message.equal,X86_64.discv5_send_message.equal,
    every_call_site_exact⟩

def Encoding (w : Wire) (i : Input) :=
  RequestMessage.reference w.id w.kind w.sequence w.distances =
    .ok (MsgFinish.reference w.request.kind w.request.payload) ∧
    Reply.Assembled w.request (w.packet i)

theorem encoded_calls {xs es} (h : Chain (Audit auth c) xs s es t) :
    ∀ j : Fin 32, (.message j) ∈ xs → Encoding (wireAt (byteView initial.mem) l j.val) (feed l (byteView initial.mem) a i j.val) := by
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
  trace : Chain (ChildSafety auth c) (script l (byteView initial.mem) a) initial es v
  order : (script l (byteView initial.mem) a).filterMap (emission l (byteView initial.mem) a i) = reference (byteView initial.mem) l i (record l a.val).base
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l (byteView initial.mem) a) → Encoding (wireAt (byteView initial.mem) l j.val) (feed l (byteView initial.mem) a i j.val)
  history : History l code (byteView initial.mem) (reference (byteView initial.mem) l i (record l a.val).base) (byteView v.mem)
  slots : ∀ j : Fin 32, ResultAt l a (byteView initial.mem) (byteView v.mem) i j
  source : PacketEncode.SameBytes (byteView initial.mem) (byteView v.mem) (record l a.val)
  counter : PacketEncode.SameBytes (byteView initial.mem) (byteView v.mem) (requestCounter l)
  finalState : Core (byteView v.mem) l (feed l (byteView initial.mem) a i 32)

theorem settled (h : Boundary auth c) {es} (run : Execution c es t) :
    Settlement auth c es t := by
  obtain ⟨path,result⟩ := h.env.complete.2 _ _ run
  obtain ⟨history,slots,source,counter,finalState⟩ := result.effect.result
  exact ⟨(protection h run).calls,script_order _ _ _ _,encoded_calls path,history,slots,source,counter,finalState⟩


end Discv5.RequestsResend.X86_64
