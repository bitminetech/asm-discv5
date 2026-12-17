import ImportedProofs.Discv5RequestsResend.ARM64Refresh
namespace Discv5.RequestsResend.ARM64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

structure Entry (c : Driver l i a code initial) : Prop where
  origin : Start l i a code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  target : ∀ j, (c j).base = childPC initial.pc .send
  stop : ∀ j, (c j).stop = (sitePC initial.pc 38)
  inspect : ∀ (j : Fin 32) s, Reached c (.body (.test j)) s →
    Inv l i a code initial (.test j) s →
    s.mem.canRead ((record l j.val).base+124) 1 = true
  node : ∀ (j : Fin 32) s, Reached c (.node j) s →
    Inv l i a code initial (.node j) s →
    CompareMapping (nodeCall initial.pc s) code
  endpoint : ∀ (j : Fin 32) s, Reached c (.endpoint j) s →
    Inv l i a code initial (.endpoint j) s →
    CompareMapping (endpointCall initial.pc s) code
  refresh : ∀ (j : Fin 32) s, Reached c (.body (.refresh j)) s →
    Inv l i a code initial (.stored j) s →
    (s.mem.canRead (l.scratch.base+24) 8 = true ∧ s.mem.canWrite ((record l j.val).base+128) 8 = true)
  exit : ∀ s, Reached c (.body .leave) s →
    Inv l i a code initial (.inspect 32) s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  format : ∀ (j : Fin 32) s, Reached c (.message j) s →
    Inv l i a code initial (.ready j) s →
    RequestMessage.ARM64.DispatchMapping (messageCall initial.pc s) code
  transport : ∀ (j : Fin 32) s, Reached c (.send j) s →
    Inv l i a code initial (.formatted j) s →
    ∃ v : (selectSlot l j).Valid ((issue l initial.mem a i j).input),
      SendMessage.ARM64.ReplyHost v (c j) (sendCall initial.pc s)
  nonce : ∀ (j : Fin 32) s, Reached c (.nonce j) s →
    Inv l i a code initial (.sent j) s →
    CopyMapping (nonceCall initial.pc s) code

variable {c : Driver l i a code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge l initial.mem a)
      (script l initial.mem a) initial (Inv l i a code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | self j eq no => exact self_rule o w (h.guard _ _ before) eq no
  | other j ne => exact other_rule o w (h.guard _ _ before) ne
  | idle j state no => exact idle_rule o w (h.guard _ _ before) (h.inspect j _ before w) state no
  | waiting j state => exact waiting_rule o w (h.guard _ _ before) (h.inspect j _ before w) state
  | node j => exact node_rule o w (h.guard _ _ before) (h.node j _ before w)
  | different j eq no => exact different_rule o w (h.guard _ _ before) eq no
  | same j eq => exact same_rule o w (h.guard _ _ before) eq
  | endpoint j => exact endpoint_rule o w (h.guard _ _ before) (h.endpoint j _ before w)
  | moved j eq no => exact moved_rule o w (h.guard _ _ before) eq no
  | matchPeer j eq yes => exact matchPeer_rule o w (h.guard _ _ before) eq yes
  | refresh j => exact refresh_rule o w (h.guard _ _ before) (h.refresh j _ before w)
  | advance j => exact advance_rule o w (h.guard _ _ before)
  | leave => exact leave_rule o w (h.guard _ _ before) (h.exit _ before w)
  | format j => exact format_rule o w (h.guard _ _ before) (h.format j _ before w)
  | send j => exact send_rule o w (h.guard _ _ before) (h.target j) (h.stop j) (h.transport j _ before w)
  | nonce j => exact nonce_rule o w (h.guard _ _ before) (h.nonce j _ before w)

theorem Entry.complete (h : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (script l initial.mem a) initial es t ∧ ResultState l i a code initial t :=
  h.rules.complete (program_path l initial.mem a) rfl


end Discv5.RequestsResend.ARM64
