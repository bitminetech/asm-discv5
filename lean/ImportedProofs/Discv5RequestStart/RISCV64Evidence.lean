import ImportedProofs.Discv5RequestStart.RISCV64Disclose
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

structure Links : Prop where
  zero : Equal Zero.RISCV64.requirements
  copy : Equal Copy.RISCV64.requirements
  message : Equal RequestMessage.RISCV64.requirements
  send : Equal SendMessage.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_zero.equal,RISCV64.discv5_copy.equal,
    RISCV64.discv5_request_message.equal,RISCV64.discv5_send_message.equal,
    fun _ h => every_call_site_exact h⟩

def Encoding (w : Wire) (i : Input) :=
  RequestMessage.reference w.id w.kind w.sequence w.distances =
    .ok (MsgFinish.reference w.request.kind w.request.payload) ∧
    Reply.Assembled w.request (w.packet i)

theorem encoded_calls {xs es} (h : Chain (Audit c) xs s es t) :
    ∀ j : Fin 32, (.message j) ∈ xs → Encoding (message l a (ramView p initial)) i := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro j hit
    rcases List.mem_cons.mp hit with eq | later
    · subst_vars
      cases one with
      | message _ data => exact ⟨Wire.encoded _ data.valid,Wire.assembled _ data.valid _⟩
    exact ih j later

structure Settlement (c : Driver p base l i a code initial) (es : List Event) (v : Machine) : Prop where
  trace : Chain (ChildSafety c) (script l (ramView p initial)) initial es v
  order : (script l (ramView p initial)).filterMap (emission l (ramView p initial) a i) = deliveries l (ramView p initial) a i
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l (ramView p initial)) → Encoding (message l a (ramView p initial)) i
  outcomes : (deliveries l (ramView p initial) a i).map Emission.result = (reference l a i (ramView p initial)).sent.toList
  finalState : Outcome l a i code (ramView p initial) (ramView p v)

theorem settled (h : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t := by
  obtain ⟨path,result⟩ := h.env.complete.2 _ _ run
  exact ⟨(protection h run).calls,script_order _ _ _ _,encoded_calls path,sent_results _ _ _ _,result.effect⟩


end Discv5.RequestStart.RISCV64
