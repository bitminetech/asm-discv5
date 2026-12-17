import ImportedProofs.Discv5RequestsResend.RISCV64Pair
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

variable {c : Driver p base l i a code initial}

variable {i' : Input} {other s' t' : Machine}
variable {d : Driver p base l i' a code other}

theorem every_trace (same : Comparable c d)
    (h : Entry c) (h' : Entry d)
    {es fs} (left : Execution c es t) (right : Execution d fs t') :
    es = fs := by
  have one := (h.complete.2 _ _ left).1
  have two := (h'.complete.2 _ _ right).1
  rw [← same.order] at two
  obtain ⟨opener,closer⟩ := local_trace same
  apply one.agree two
  intro op mem s e v s' e' v' first second
  cases op with
  | body part =>
    cases first
    cases second
    cases part <;> simp only [localTrace,opener,closer]
  | node j => exact match_node same h.origin h'.origin first second
  | endpoint j => exact match_endpoint same h.origin h'.origin first second
  | message j => exact match_message same h.origin h'.origin mem first second
  | nonce j => exact match_nonce same h.origin h'.origin first second
  | send j =>
    cases first with
    | @send _ u _ _ ys _ _ en run target _ _ _ _ =>
      cases second with
      | @send _ u' _ _ ys' _ _ en' run' target' _ _ _ _ =>
        obtain ⟨choice,links⟩ := same.choices j mem
        have pc := target.trans target'.symm
        have pub : SendMessage.RISCV64.Comparable (c j) (d j) u u' :=
          ⟨en.call.origin,en'.call.origin,choice,pc,links⟩
        have equal := RISCV64.discv5_send_message.equal.publicTrace p (selectSlot l j) _ _
          (Reply.loan l code) (c j) (d j) u u' en en' pub _ _ _ _ run run'
        rw [equal]


end Discv5.RequestsResend.RISCV64
