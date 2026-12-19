import ImportedProofs.Discv5OnHandshake.RISCV64Erasure

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


def Event.steps (c : Driver p linked l code d b initial) (i : Input) : Event → Nat
  | .native xs => xs.length
  | .probe xs => xs.length
  | .decode n => n
  | .equal xs => xs.length
  | .node xs => xs.length
  | .verify _ n => n
  | .copy xs => xs.length
  | .derive xs => xs.steps
  | .decrypt _ => (MessageDecrypt.RISCV64.wrapperBudget (packetList i c.offset) i.header)
  | .put xs => xs.length
  | .add xs => xs.length
  | .dispatch xs => (xs.map HandleMessage.RISCV64.Event.steps).sum

inductive Allowance (c : Driver p linked l code d b initial) (i : Input) (plan : List (Part Access)) :
    Part Access → Nat → Prop where
  | native (ops) : Allowance c i plan (.native ops) ops.length
  | probe : Allowance c i plan (.child .probe) 20000
  | decode : Allowance c i plan (.child .decode) (ENRDecode.RISCV64.decoderBound c.record)
  | equal : Allowance c i plan (.child .equal) 292
  | node : Allowance c i plan (.child .node) 133521
  | verify : Allowance c i plan (.child .verify) IDVerify.RISCV64.invocationBound
  | sender : Allowance c i plan (.child .sender) 226
  | recipient : Allowance c i plan (.child .recipient) 226
  | derive : Allowance c i plan (.child .derive) DeriveKeys.RISCV64.limit
  | decrypt : Allowance c i plan (.child .openMessage) (MessageDecrypt.RISCV64.wrapperBudget (packetList i c.offset) i.header)
  | put : Allowance c i plan (.child .put) 155945
  | add : Allowance c i plan (.child .add) OnAddNode.Target.riscv64.nodeSteps
  | dispatch {j s n} (atCall : RequestDispatch.Prefix (Step c i) plan initial (.child .dispatch) s)
      (key : UsesKey i j)
      (entry : HandleMessage.RISCV64.Boundary (c.handler i j s) (plaintext i j) 24)
      (budget : HandleMessage.RISCV64.Budget (c.handler i j s)
        (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) s l 24
          (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList)) n) :
      Allowance c i plan (.child .dispatch) n

def Budget (c : Driver p linked l code d b initial) (i : Input) (total : Nat) :=
  ∃ ns, List.Forall₂ (Allowance c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i)) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) ns ∧ total ≤ ns.sum

theorem priced {plan op e}
    (prior : RequestDispatch.Prefix (Step c i) plan initial op s) (one : Audit c i op s e t) :
    ∃ n, Allowance c i plan op n ∧ (Event.steps c i) e ≤ n := by
  cases one with
  | native => exact ⟨_,.native _,le_rfl⟩
  | probe _ _ _ _ _ lim _ => exact ⟨_,.probe,lim⟩
  | decode _ _ _ _ _ _ _ _ _ _ _ lim => exact ⟨_,.decode,lim⟩
  | equal _ _ _ _ lim => exact ⟨_,.equal,lim.le⟩
  | node _ _ _ _ _ lim _ => exact ⟨_,.node,lim⟩
  | verify _ _ _ _ _ _ _ _ _ _ _ _ lim _ => exact ⟨_,.verify,lim⟩
  | sender _ _ _ path => exact ⟨_,.sender,path.count.le⟩
  | recipient _ _ _ path => exact ⟨_,.recipient,path.count.le⟩
  | derive _ _ _ _ _ _ path => exact ⟨_,.derive,path.limit⟩
  | decrypt _ _ _ _ _ _ lim _ => exact ⟨_,.decrypt,le_rfl⟩
  | put _ _ _ _ _ lim => exact ⟨_,.put,lim⟩
  | add _ _ _ _ _ lim => exact ⟨_,.add,lim⟩
  | dispatch _ _ key _ entry _ lim _ _ => exact ⟨_,.dispatch prior key entry lim,le_rfl⟩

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

theorem limits {es} (audit : Chain (Audit c i) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) initial es t) :
    es.length ≤ 37 ∧ (es.flatMap Event.localOps).length ≤ 132 ∧
    Budget c i (es.map (Event.steps c i)).sum := by
  rw [local_trace audit]
  exact ⟨audit.length.le.trans (Plan.parts_bound _ _),local_bound _ _ _ _,
    bill (before := []) rfl (.nil _) audit⟩

end Discv5.OnHandshake.RISCV64
