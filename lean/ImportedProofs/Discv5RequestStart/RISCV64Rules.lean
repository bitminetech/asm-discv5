import ImportedProofs.Discv5RequestStart.RISCV64Refresh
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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

structure Entry (c : Driver p base l i a code initial) : Prop where
  origin : Start p base l i a code initial
  guard : ∀ op s, Reached c op s → Guard p base initial s
  target : ∀ j, (c j).base = childPC base .send
  stop : ∀ j, (c j).stop = (sitePC base 64)
  inspect : ∀ (j : Fin 32) s, Reached c (.body (.test j.val)) s →
    Inv p base l i a code initial (.inspect j.val) s →
    ByteRead p (put s .nextPC (fallPC base 24)) ((record l j.val).base+124#64)
  empty : ∀ s, Reached c (.body .full) s →
    Inv p base l i a code initial (.inspect 32) s →
    ExitPlatform p initial (full base s) base
  clear : ∀ (j : Fin 32) s, Reached c (.clear j) s →
    Inv p base l i a code initial (.free j) s →
    ClearMapping p (childPC base .zero) (clearCall s base (record l j.val).base) code
  copy : ∀ (j : Fin 32) s, Reached c (.node j) s →
    Inv p base l i a code initial (.clear j) s →
    CopyMapping p (childPC base .copy) (nodeCall s base (record l j.val).base a.node) code
  fill : ∀ (j : Fin 32) s, Reached c (.body (.fill j)) s →
    Inv p base l i a code initial (.copied j) s →
    FillGrant p base l i a j initial s
  found : ∀ (j : Fin 32) s, Reached c (.body .found) s →
    Inv p base l i a code initial (.stored j) s →
    ExitPlatform p initial (found base (record l j.val).base s) base
  format : ∀ (j : Fin 32) s, Reached c (.message j) s →
    Inv p base l i a code initial (.ready j) s →
    RequestMessage.RISCV64.DispatchMapping p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message) code
  transport : ∀ (j : Fin 32) s, Reached c (.send j) s →
    Inv p base l i a code initial (.formatted j) s →
    ∃ v : (selectSlot l j).Valid (packet l a i (ramView p initial)),
      SendMessage.RISCV64.ReplyHost v (c j) (sendCall s base l.scratch.base (record l j.val).base)
  nonce : ∀ (j : Fin 32) s, Reached c (.nonce j) s →
    Inv p base l i a code initial (.sent j) s →
    CopyMapping p (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) code

variable {c : Driver p base l i a code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge l (ramView p initial))
      (script l (ramView p initial)) initial (Inv p base l i a code initial) := by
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
      Chain (Audit c) (script l (ramView p initial)) initial es t ∧ ResultState l i a code p initial t :=
  h.rules.complete (program_path l (ramView p initial)) rfl


end Discv5.RequestStart.RISCV64
