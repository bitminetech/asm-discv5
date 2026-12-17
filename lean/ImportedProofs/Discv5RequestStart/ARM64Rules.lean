import ImportedProofs.Discv5RequestStart.ARM64Refresh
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

structure Entry (c : Driver l i a code initial) : Prop where
  origin : Start l i a code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  target : ∀ j, (c j).base = childPC initial.pc .send
  stop : ∀ j, (c j).stop = (sitePC initial.pc 59)
  inspect : ∀ (j : Fin 32) s, Reached c (.body (.test j.val)) s →
    Inv l i a code initial (.inspect j.val) s →
    s.mem.canRead ((record l j.val).base+124) 1 = true
  empty : ∀ s, Reached c (.body .full) s →
    Inv l i a code initial (.inspect 32) s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  clear : ∀ (j : Fin 32) s, Reached c (.clear j) s →
    Inv l i a code initial (.free j) s →
    ClearMapping (clearCall initial.pc s) code
  copy : ∀ (j : Fin 32) s, Reached c (.node j) s →
    Inv l i a code initial (.clear j) s →
    CopyMapping (nodeCall initial.pc s) code
  fill : ∀ (j : Fin 32) s, Reached c (.body (.fill j)) s →
    Inv l i a code initial (.copied j) s →
    FillGrant l i a j initial s
  found : ∀ (j : Fin 32) s, Reached c (.body .found) s →
    Inv l i a code initial (.stored j) s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  format : ∀ (j : Fin 32) s, Reached c (.message j) s →
    Inv l i a code initial (.ready j) s →
    RequestMessage.ARM64.DispatchMapping (messageCall initial.pc s) code
  transport : ∀ (j : Fin 32) s, Reached c (.send j) s →
    Inv l i a code initial (.formatted j) s →
    ∃ v : (selectSlot l j).Valid (packet l a i initial.mem),
      SendMessage.ARM64.ReplyHost v (c j) (sendCall initial.pc s)
  nonce : ∀ (j : Fin 32) s, Reached c (.nonce j) s →
    Inv l i a code initial (.sent j) s →
    CopyMapping (nonceCall initial.pc s) code

variable {c : Driver l i a code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge l initial.mem)
      (script l initial.mem) initial (Inv l i a code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | skip j ne => exact skip_rule o w (h.guard _ _ before) (h.inspect j _ before w) ne
  | advance j => exact advance_rule o w (h.guard _ _ before)
  | full all => exact full_rule o w (h.guard _ _ before) (h.empty _ before w) all
  | choose j hit => exact choose_rule o w (h.guard _ _ before) (h.inspect j _ before w) hit
  | clear j => exact clear_rule o w (h.guard _ _ before) (h.clear j _ before w)
  | copy j => exact copy_rule o w (h.guard _ _ before) (h.copy j _ before w)
  | fill j => exact fill_rule o w (h.guard _ _ before) (h.fill j _ before w)
  | found j => exact found_rule o w (h.guard _ _ before) (h.found j _ before w)
  | format j => exact format_rule o w (h.guard _ _ before) (h.format j _ before w)
  | send j => exact send_rule o w (h.guard _ _ before) (h.target j) (h.stop j) (h.transport j _ before w)
  | nonce j => exact nonce_rule o w (h.guard _ _ before) (h.nonce j _ before w)

theorem Entry.complete (h : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (script l initial.mem) initial es t ∧ ResultState l i a code initial t :=
  h.rules.complete (program_path l initial.mem) rfl


end Discv5.RequestStart.ARM64
