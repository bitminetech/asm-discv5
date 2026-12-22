import ImportedProofs.Discv5OnMessagePacket.RISCV64LocalSafety

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch (Prefix)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

theorem raw_step (op s e t) (h : Audit c i op s e t) : Step c i op s e t := by
  cases h with
  | native path _ => exact .native path rfl
  | session _ path _ _ => exact .session path
  | decrypt _ _ _ path _ _ => exact .decrypt path
  | dispatch _ path _ _ _ => exact .dispatch path
  | scan _ path _ _ => exact .scan path
  | create _ path _ _ => exact .create path
  | send _ path _ _ => exact .send path

theorem local_trace {ops es} (path : Chain (Audit c i) ops s es t) :
    es.flatMap Event.localOps = ops.flatMap Part.localOps := by
  induction path with
  | nil => rfl
  | cons one _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih]
    cases one <;> rfl

theorem local_limit :
    (((route linked l initial).parts i).flatMap Part.localOps).length ≤ 72 := by
  unfold Route.parts
  cases session i <;> cases reference i <;> exact Nat.le_of_ble_eq_true rfl

/-- The decryptor records accesses separately from retired instructions.
    Charge its full wrapper bound. Audit.decrypt supplies the retirement path. -/
def Event.steps (c : Driver p linked l code d b initial) (i : Input) : Event → Nat
  | .native xs => xs.length
  | .session xs => xs.length
  | .decrypt _ => MessageDecrypt.RISCV64.wrapperBudget (packetList i c.offset) i.header
  | .dispatch xs => (xs.map HandleMessage.RISCV64.Event.steps).sum
  | .scan xs => xs.length
  | .create xs => xs.length
  | .send xs => xs.length

inductive Allowance (c : Driver p linked l code d b initial) (i : Input) (plan : List (Part Access)) :
    Part Access → Nat → Prop where
  | native (ops) : Allowance c i plan (.native ops) ops.length
  | session : Allowance c i plan .session 153382
  | decrypt (k) : Allowance c i plan (.decrypt k) (MessageDecrypt.RISCV64.wrapperBudget (packetList i c.offset) i.header)
  | dispatch {j s n} (atCall : Prefix (Step c i) plan initial (.dispatch j) s)
      (entry : HandleMessage.RISCV64.Boundary (c.handler j s) (plaintext i j) 24)
      (budget : HandleMessage.RISCV64.Budget (c.handler j s)
        (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) s l 24
          (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList)) n) :
      Allowance c i plan (.dispatch j) n
  | scan (pass) : Allowance c i plan (.scan pass) 20000
  | create (j) :
      Allowance c i plan (.create j) (ChallengeNew.RISCV64.budget)
  | send (j issue) : Allowance c i plan (.send j issue) SendWhoareyou.RISCV64.stepBound

def Budget (c : Driver p linked l code d b initial) (i : Input) (total : Nat) :=
  ∃ ns, List.Forall₂ (Allowance c i ((route linked l initial).parts i)) ((route linked l initial).parts i) ns ∧ total ≤ ns.sum

theorem priced {plan op e}
    (prior : Prefix (Step c i) plan initial op s) (one : Audit c i op s e t) :
    ∃ n, Allowance c i plan op n ∧ (Event.steps c i) e ≤ n := by
  cases one with
  | native => exact ⟨_,.native _,le_rfl⟩
  | session _ _ bound _ => exact ⟨_,.session,bound⟩
  | decrypt _ _ _ _ _ _ => exact ⟨_,.decrypt _,le_rfl⟩
  | dispatch entry _ bound _ _ => exact ⟨_,.dispatch prior entry bound,le_rfl⟩
  | scan _ _ bound _ => exact ⟨_,.scan _,bound⟩
  | create _ _ bound _ => exact ⟨_,.create _,bound⟩
  | send _ _ bound _ => exact ⟨_,.send _ _,bound⟩

theorem bill {plan before ops prior es}
    (split : plan = before ++ ops) (seen : Chain (Step c i) before initial prior s)
    (path : Chain (Audit c i) ops s es t) :
    ∃ ns, List.Forall₂ (Allowance c i plan) ops ns ∧ (es.map (Event.steps c i)).sum ≤ ns.sum := by
  induction path generalizing prior before with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | @cons op ops s u v e es first _ ih =>
    obtain ⟨n,item,limit⟩ := priced (plan := plan) ⟨_,_,_,split,seen⟩ first
    have next : plan = (before ++ [op]) ++ ops := by simp [split]
    obtain ⟨ns,charges,le⟩ := ih next (seen.append (.single (raw_step _ _ _ _ first)))
    exact ⟨n::ns,.cons item charges,Nat.add_le_add limit le⟩

theorem limits {es} (env : Boundary c i) (path : Execution c i es t) :
    es.length ≤ 17 ∧ (es.flatMap Event.localOps).length ≤ 72 ∧
    Budget c i (es.map (Event.steps c i)).sum := by
  have audit := ((packet_complete env).2 _ _ path).1
  rw [local_trace audit]
  exact ⟨audit.length.le.trans (Route.count _ _),local_limit,
    bill (before := []) rfl (.nil _) audit⟩

end Discv5.OnMessagePacket.RISCV64
