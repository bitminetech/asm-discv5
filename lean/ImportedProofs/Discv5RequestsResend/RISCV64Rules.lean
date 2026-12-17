import ImportedProofs.Discv5RequestsResend.RISCV64Refresh
noncomputable section

namespace Discv5.RequestsResend.RISCV64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

structure Entry (c : Driver p base l i a code initial) : Prop where
  origin : Start p base l i a code initial
  guard : ∀ op s, Reached c op s → Guard p base initial s
  target : ∀ j, (c j).base = childPC base .send
  stop : ∀ j, (c j).stop = (sitePC base 42)
  inspect : ∀ (j : Fin 32) s, Reached c (.body (.test j)) s →
    Inv p base l i a code initial (.test j) s →
    ByteRead p (put s .nextPC (fallPC base 22)) ((record l j.val).base+124#64)
  node : ∀ (j : Fin 32) s, Reached c (.node j) s →
    Inv p base l i a code initial (.node j) s →
    CompareMapping p (nodeCall s base (record l j.val).base (record l a.val).base) code
  endpoint : ∀ (j : Fin 32) s, Reached c (.endpoint j) s →
    Inv p base l i a code initial (.endpoint j) s →
    CompareMapping p (endpointCall s base (record l j.val).base (record l a.val).base) code
  refresh : ∀ (j : Fin 32) s, Reached c (.body (.refresh j)) s →
    Inv p base l i a code initial (.stored j) s →
    (WordRead p (put s .nextPC (fallPC base 46)) (l.scratch.base+24#64) ∧
      OrdinaryWordWrite (put (expiry base ((issue l (ramView p initial) a i j).input).now s) .nextPC (fallPC base 48))
        ((record l j.val).base+128#64) (p.physical ((record l j.val).base+128#64)))
  exit : ∀ s, Reached c (.body .leave) s →
    Inv p base l i a code initial (.inspect 32) s →
    ExitPlatform p initial s base
  format : ∀ (j : Fin 32) s, Reached c (.message j) s →
    Inv p base l i a code initial (.ready j) s →
    RequestMessage.RISCV64.DispatchMapping p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message) code
  transport : ∀ (j : Fin 32) s, Reached c (.send j) s →
    Inv p base l i a code initial (.formatted j) s →
    ∃ v : (selectSlot l j).Valid ((issue l (ramView p initial) a i j).input),
      SendMessage.RISCV64.ReplyHost v (c j) (sendCall s base l.scratch.base (record l j.val).base)
  nonce : ∀ (j : Fin 32) s, Reached c (.nonce j) s →
    Inv p base l i a code initial (.sent j) s →
    CopyMapping p (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) code

variable {c : Driver p base l i a code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge l (ramView p initial) a)
      (script l (ramView p initial) a) initial (Inv p base l i a code initial) := by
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
      Chain (Audit c) (script l (ramView p initial) a) initial es t ∧ ResultState l i a code p initial t :=
  h.rules.complete (program_path l (ramView p initial) a) rfl


end Discv5.RequestsResend.RISCV64
