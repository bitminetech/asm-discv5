import ImportedProofs.Discv5RequestsResend.X86_64Pair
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

variable {i' : Input} {other s' t' : Cpu} {auth' : MsgFinish.X86_64.Authority}
variable {d : Driver l i' a code other}

theorem every_trace (same : Comparable c d)
    (h : Entry auth c) (h' : Entry auth' d)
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
    cases part <;> simp only [localTrace,opener,closer,same.start]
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
        have pc := target.trans ((congrArg (fun base => childPC base .send) same.start).trans target'.symm)
        have pub : SendMessage.X86_64.Comparable (c j) (d j) u u' :=
          ⟨en.call.origin,en'.call.origin,choice,pc,links⟩
        have equal := X86_64.discv5_send_message.equal.publicTrace (selectSlot l j) _ _
          (Reply.loan l code) (c j) (d j) u u' en en' pub _ _ _ _ run run'
        rw [equal,same.start]


end Discv5.RequestsResend.X86_64
