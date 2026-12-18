import ImportedProofs.Discv5HandleMessage.RISCV64Charge
import ImportedProofs.Discv5HandleMessage.RISCV64Together

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}

open RequestDispatch (Prefix)

inductive Allowance (c : Driver p base l code d b initial) (plan : List (Part Access)) : Part Access → Nat → Prop where
  | native (ops) : Allowance c plan (.native ops) ops.length
  | copy {payload dst src n} (small : n ≤ 1279) :
      Allowance c plan (.copy payload dst src n) (7*n + 4)
  | decoder {body} (admitted : RLPDecode.Site.admits .message body) :
      Allowance c plan (.decode body) (2048 * (1 + body.size))
  | field (fields) : Allowance c plan (.field fields) Discv5.Requirements.MsgField.RISCV64.bound
  | handler {s id xs h n}
      (atCall : Prefix (Step c) plan initial (.handle id xs h) s)
      (entry : (selectedService c id xs h s).entry)
      (limit : handlerBudget p (childPC base (callee h)) (childLayout l (c.child h)) (ramView p initial) d b id xs code s h
        (c.select id xs h s) n) :
      Allowance c plan (.handle id xs h) n

def Budget (c : Driver p base l code d b initial) (plan : List (Part Access)) (total : Nat) :=
  ∃ ns, List.Forall₂ (Allowance c plan) plan ns ∧ total ≤ ns.sum

theorem priced {plan op e}
    (prior : Prefix (Step c) plan initial op s) (one : Audit c op s e t) :
    ∃ n, Allowance c plan op n ∧ e.steps ≤ n := by
  cases one with
  | native => exact ⟨_,.native _,le_rfl⟩
  | copy _ _ small moved => exact ⟨_,.copy small,moved.2.2.1⟩
  | field _ _ _ _ bound _ => exact ⟨_,.field _,bound⟩
  | decoder progress =>
    obtain ⟨size,_,_,_,len,bound,_⟩ := progress
    exact ⟨_,.decoder size,len.le.trans bound⟩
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
    (parts base initial l offset body decision).length ≤ 15 := by
  cases decision with
  | identified id xs target => cases target <;> exact Nat.le_of_ble_eq_true rfl
  | _ => exact Nat.le_of_ble_eq_true rfl

theorem limits {es} (env : Boundary c plaintext offset) (path : Execution c plaintext offset es t) :
    es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 110 ∧
    Budget c (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) (es.map Event.steps).sum := by
  obtain ⟨_,audit,_,bound,_⟩ := postcondition env path
  exact ⟨audit.length.le.trans (parts_count _),bound,bill (before := []) rfl (.nil _) audit⟩

end Discv5.HandleMessage.RISCV64
