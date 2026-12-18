import ImportedProofs.Discv5HandleMessage.X86_64Charge
import ImportedProofs.Discv5HandleMessage.X86_64Together

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}
open Rlp.Reference (Record itemAt)
variable {c : Driver auth l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}

open RequestDispatch (Prefix)

inductive Allowance (c : Driver auth l code d b initial) (plan : List (Part Access)) : Part Access → Nat → Prop where
  | native (ops) : Allowance c plan (.native ops) ops.length
  | copy {payload dst src n} (small : n ≤ 1279) :
      Allowance c plan (.copy payload dst src n) (7*n + 4)
  | decoder {body} (admitted : RLPDecode.Site.admits .message body) :
      Allowance c plan (.decode body) (2048 * (1 + body.size))
  | field (fields) : Allowance c plan (.field fields) Discv5.Requirements.MsgField.X86_64.bound
  | handler {s id xs h n}
      (atCall : Prefix (Step c) plan initial (.handle id xs h) s)
      (entry : (selectedService c id xs h s).entry)
      (limit : handlerBudget auth (childLayout l (c.child h)) (byteView initial.mem) d b id xs code s h
        (c.select id xs h s) n) :
      Allowance c plan (.handle id xs h) n

def Budget (c : Driver auth l code d b initial) (plan : List (Part Access)) (total : Nat) :=
  ∃ ns, List.Forall₂ (Allowance c plan) plan ns ∧ total ≤ ns.sum

theorem priced {plan op e}
    (prior : Prefix (Step c) plan initial op s) (one : Audit c op s e t) :
    ∃ n, Allowance c plan op n ∧ e.steps ≤ n := by
  cases one with
  | native => exact ⟨_,.native _,le_rfl⟩
  | copy _ _ small moved => exact ⟨_,.copy small,moved.2.2.1⟩
  | field _ _ _ _ bound _ => exact ⟨_,.field _,bound⟩
  | decoder progress =>
    obtain ⟨size,_,_,_,bound,_⟩ := progress
    exact ⟨_,.decoder size,bound⟩
  | @handler id xs h s t ys entry run budget _ _ _ _ _ =>
    have child := handler_cost (c.select id xs h s) ys budget run
    exact ⟨_,.handler prior entry child,le_rfl⟩

theorem bill {plan before ops prior es}
    (split : plan = before ++ ops) (seen : Chain (Step c) before initial prior s)
    (path : Chain (Audit c) ops s es t) :
    ∃ ns, List.Forall₂ (Allowance c plan) ops ns ∧ (es.map Event.steps).sum ≤ ns.sum := by
  induction path generalizing prior before with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | @cons op ops s u v e es first _ ih =>
    obtain ⟨n,item,limit⟩ := priced (plan := plan) ⟨_,_,_,split,seen⟩ first
    have next : plan = (before ++ [op]) ++ ops := by simp [split]
    obtain ⟨ns,charges,le⟩ := ih next (seen.append (.single (raw_step _ _ _ _ first)))
    exact ⟨n::ns,.cons item charges,Nat.add_le_add limit le⟩

theorem parts_count (decision : Decision) :
    (parts initial l offset body decision).length ≤ 15 := by
  cases decision with
  | identified id xs target => cases target <;> exact Nat.le_of_ble_eq_true rfl
  | _ => exact Nat.le_of_ble_eq_true rfl

theorem limits {es} (env : Boundary c plaintext offset) (path : Execution c plaintext offset es t) :
    es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 79 ∧
    Budget c (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) (es.map Event.steps).sum := by
  obtain ⟨_,audit,_,bound,_⟩ := postcondition env path
  exact ⟨audit.length.le.trans (parts_count _),bound,bill (before := []) rfl (.nil _) audit⟩

end Discv5.HandleMessage.X86_64
