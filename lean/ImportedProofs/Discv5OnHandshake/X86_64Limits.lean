import ImportedProofs.Discv5OnHandshake.X86_64Erasure

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}


def Event.steps : Event → Nat
  | .native xs => xs.length
  | .probe xs => xs.length
  | .decode xs => xs.length
  | .equal xs => xs.length
  | .node xs => xs.length
  | .verify xs => xs.length
  | .copy xs => xs.length
  | .derive xs => xs.length
  | .decrypt xs => xs.length
  | .put xs => xs.length
  | .add xs => xs.length
  | .dispatch xs => (xs.map HandleMessage.X86_64.Event.steps).sum

inductive Allowance (c : Driver auth l code d b initial) (i : Input) (plan : List (Part Access)) :
    Part Access → Nat → Prop where
  | native (ops) : Allowance c i plan (.native ops) ops.length
  | probe : Allowance c i plan (.child .probe) 19998
  | decode : Allowance c i plan (.child .decode) (ENRDecode.X86_64.instructionBudget)
  | equal : Allowance c i plan (.child .equal) 295
  | node : Allowance c i plan (.child .node) 135273
  | verify : Allowance c i plan (.child .verify) IDVerify.X86_64.instructionBudget
  | sender : Allowance c i plan (.child .sender) 36
  | recipient : Allowance c i plan (.child .recipient) 36
  | derive : Allowance c i plan (.child .derive) DeriveKeys.X86_64.limit
  | decrypt : Allowance c i plan (.child .openMessage) (MessageDecrypt.X86_64.openBudget i.packet i.header)
  | put : Allowance c i plan (.child .put) 157585
  | add : Allowance c i plan (.child .add) OnAddNode.Target.x86_64.nodeSteps
  | dispatch {j s n} (atCall : RequestDispatch.Prefix (Step c i) plan initial (.child .dispatch) s)
      (key : UsesKey i j)
      (entry : HandleMessage.X86_64.Boundary (c.handler i j s) (plaintext i j) 24)
      (budget : HandleMessage.X86_64.Budget (c.handler i j s)
        (HandleMessage.X86_64.parts s l 24
          (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList)) n) :
      Allowance c i plan (.child .dispatch) n

def Budget (c : Driver auth l code d b initial) (i : Input) (total : Nat) :=
  ∃ ns, List.Forall₂ (Allowance c i ((plan l initial).parts i)) ((plan l initial).parts i) ns ∧ total ≤ ns.sum

theorem priced {plan op e}
    (prior : RequestDispatch.Prefix (Step c i) plan initial op s) (one : Audit c i op s e t) :
    ∃ n, Allowance c i plan op n ∧ Event.steps e ≤ n := by
  cases one with
  | native => exact ⟨_,.native _,le_rfl⟩
  | probe _ _ _ _ _ lim _ => exact ⟨_,.probe,lim⟩
  | decode _ _ _ _ _ _ _ safe => exact ⟨_,.decode,safe.bounded⟩
  | equal _ _ _ _ lim => exact ⟨_,.equal,lim.le⟩
  | node _ _ _ _ _ lim _ => exact ⟨_,.node,lim⟩
  | verify _ _ _ _ _ _ _ _ _ _ _ lim _ => exact ⟨_,.verify,lim⟩
  | sender _ _ _ path => exact ⟨_,.sender,path.count.le⟩
  | recipient _ _ _ path => exact ⟨_,.recipient,path.count.le⟩
  | derive _ _ _ _ _ path => exact ⟨_,.derive,path.limit⟩
  | decrypt _ _ _ _ _ _ lim _ => exact ⟨_,.decrypt,lim⟩
  | put _ _ _ _ _ lim => exact ⟨_,.put,lim⟩
  | add _ _ _ _ _ lim => exact ⟨_,.add,lim⟩
  | dispatch _ _ key _ entry _ lim _ _ => exact ⟨_,.dispatch prior key entry lim,le_rfl⟩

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

theorem limits {es} (audit : Chain (Audit c i) ((plan l initial).parts i) initial es t) :
    es.length ≤ 37 ∧ (es.flatMap Event.localOps).length ≤ 92 ∧
    Budget c i (es.map Event.steps).sum := by
  rw [local_trace audit]
  exact ⟨audit.length.le.trans (Plan.parts_bound _ _),local_bound _ _ _,
    bill (before := []) rfl (.nil _) audit⟩

end Discv5.OnHandshake.X86_64
