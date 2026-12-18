import ImportedProofs.Discv5OnMessagePacket.X86_64LocalSafety

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)
open RequestDispatch (Chain)
open Crypto.X86_64 (byteView)
open PacketEncode.X86_64 (fixedRegs)
open RequestDispatch (Prefix)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

theorem raw_step (op s e t) (h : Audit c i op s e t) : Step c i op s e t := by
  cases h with
  | native path => exact .native path rfl
  | session _ path _ _ => exact .session path
  | decrypt _ _ path ret _ _ => exact .decrypt path ret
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
    (((route l initial).parts i).flatMap Part.localOps).length ≤ 57 := by
  unfold Route.parts
  cases session i <;> cases reference i <;> exact Nat.le_of_ble_eq_true rfl

def Event.steps : Event → Nat
  | .native xs => xs.length
  | .session xs => xs.length
  | .decrypt xs => xs.length
  | .dispatch xs => (xs.map HandleMessage.X86_64.Event.steps).sum
  | .scan xs => xs.length
  | .create xs => xs.length
  | .send xs => xs.length

inductive Allowance (c : Driver auth l code d b initial) (i : Input) (plan : List (Part Access)) :
    Part Access → Nat → Prop where
  | native (ops) : Allowance c i plan (.native ops) ops.length
  | session : Allowance c i plan .session 155414
  | decrypt (k) : Allowance c i plan (.decrypt k) (MessageDecrypt.X86_64.openBudget i.packet i.header)
  | dispatch {j s n} (atCall : Prefix (Step c i) plan initial (.dispatch j) s)
      (entry : HandleMessage.X86_64.Boundary (c.handler j s) (plaintext i j) 24)
      (budget : HandleMessage.X86_64.Budget (c.handler j s)
        (HandleMessage.X86_64.parts s l 24
          (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList)) n) :
      Allowance c i plan (.dispatch j) n
  | scan (pass) : Allowance c i plan (.scan pass) 19998
  | create {j s} (atCall : Prefix (Step c i) plan initial (.create j) s) :
      Allowance c i plan (.create j) (ChallengeNew.X86_64.allowance c.sha c.shaWord (ChallengeNew.X86_64.geometry s))
  | send (j issue) : Allowance c i plan (.send j issue) SendWhoareyou.X86_64.bound

def Budget (c : Driver auth l code d b initial) (i : Input) (total : Nat) :=
  ∃ ns, List.Forall₂ (Allowance c i ((route l initial).parts i)) ((route l initial).parts i) ns ∧ total ≤ ns.sum

theorem priced {plan op e}
    (prior : Prefix (Step c i) plan initial op s) (one : Audit c i op s e t) :
    ∃ n, Allowance c i plan op n ∧ Event.steps e ≤ n := by
  cases one with
  | native => exact ⟨_,.native _,le_rfl⟩
  | session _ _ bound _ => exact ⟨_,.session,bound⟩
  | decrypt _ _ _ _ bound _ => exact ⟨_,.decrypt _,bound⟩
  | dispatch entry _ bound _ _ => exact ⟨_,.dispatch prior entry bound,le_rfl⟩
  | scan _ _ bound _ => exact ⟨_,.scan _,bound⟩
  | create _ _ bound _ => exact ⟨_,.create prior,bound.le⟩
  | send _ _ bound _ => exact ⟨_,.send _ _,bound⟩

theorem bill {plan before ops prior es}
    (split : plan = before ++ ops) (seen : Chain (Step c i) before initial prior s)
    (path : Chain (Audit c i) ops s es t) :
    ∃ ns, List.Forall₂ (Allowance c i plan) ops ns ∧ (es.map Event.steps).sum ≤ ns.sum := by
  induction path generalizing prior before with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | @cons op ops s u v e es first _ ih =>
    obtain ⟨n,item,limit⟩ := priced (plan := plan) ⟨_,_,_,split,seen⟩ first
    have next : plan = (before ++ [op]) ++ ops := by simp [split]
    obtain ⟨ns,charges,le⟩ := ih next (seen.append (.single (raw_step _ _ _ _ first)))
    exact ⟨n::ns,.cons item charges,Nat.add_le_add limit le⟩

theorem limits {es} (env : Boundary c i) (path : Execution c i es t) :
    es.length ≤ 17 ∧ (es.flatMap Event.localOps).length ≤ 57 ∧
    Budget c i (es.map Event.steps).sum := by
  have audit := ((packet_complete env).2 _ _ path).1
  rw [local_trace audit]
  exact ⟨audit.length.le.trans (Route.count _ _),local_limit,
    bill (before := []) rfl (.nil _) audit⟩

end Discv5.OnMessagePacket.X86_64
