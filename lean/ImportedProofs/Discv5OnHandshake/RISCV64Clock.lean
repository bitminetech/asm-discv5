import ImportedProofs.Discv5OnHandshake.RISCV64Together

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

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {e f : Event}


/-- Costs are functions of public architectural observations. For services
    with auxiliary annotations use the certified common access report. -/
structure Costs where
  native : List Access → Nat
  probe : List ChallengeFind.RISCV64.Access → Nat
  decode : ENRDecode.RISCV64.Trace → Nat
  equal : List Model.ByteEqual.RISCV64.Observation → Nat
  node : List NodeFind.RISCV64.Access → Nat
  verify : List Crypto.RISCV64.Access → Nat → Nat
  copy : List Discv5.Copy.RISCV64.Access → Nat
  derive : DeriveKeys.RISCV64.Log → Nat
  decrypt : List Crypto.RISCV64.Access → Nat
  put : List SessionPut.RISCV64.Access → Nat
  add : List Access → Nat
  dispatch : HandleMessage.RISCV64.Costs

inductive Charge (cost : Costs) (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) {s s' t t' : Machine} :
    Part Access → Event × Event → Nat → Nat → Prop where
  | native {xs ys} :
      Charge cost c c' i j (.native xs) (.native xs,.native ys) (cost.native xs) (cost.native ys)
  | probe {xs ys} :
      Charge cost c c' i j (.child .probe) (.probe xs,.probe ys) (cost.probe xs) (cost.probe ys)
  | node {xs ys} :
      Charge cost c c' i j (.child .node) (.node xs,.node ys) (cost.node xs) (cost.node ys)
  | sender {xs ys} :
      Charge cost c c' i j (.child .sender) (.copy xs,.copy ys) (cost.copy xs) (cost.copy ys)
  | recipient {xs ys} :
      Charge cost c c' i j (.child .recipient) (.copy xs,.copy ys) (cost.copy xs) (cost.copy ys)
  | derive {xs ys} :
      Charge cost c c' i j (.child .derive) (.derive xs,.derive ys) (cost.derive xs) (cost.derive ys)
  | put {xs ys} :
      Charge cost c c' i j (.child .put) (.put xs,.put ys) (cost.put xs) (cost.put ys)
  | add {xs ys} :
      Charge cost c c' i j (.child .add) (.add xs,.add ys) (cost.add xs) (cost.add ys)
  | equal {xs ys} :
      Charge cost c c' i j (.child .equal) (.equal xs,.equal ys) (cost.equal xs) (cost.equal ys)
  | decode {e f xs ys}
      (left : DecoderReport c.record i s t e xs) (right : DecoderReport c'.record j s' t' f ys) :
      Charge cost c c' i j (.child .decode) (e,f) (cost.decode xs) (cost.decode ys)
  | verify {e f xs ys n m}
      (left : Reports c.signature s t e xs n) (right : Reports c'.signature s' t' f ys m) :
      Charge cost c c' i j (.child .verify) (e,f) (cost.verify xs n) (cost.verify ys m)
  | decrypt {xs ys} :
      Charge cost c c' i j (.child .openMessage) (.decrypt xs,.decrypt ys)
        (cost.decrypt xs) (cost.decrypt ys)
  | dispatch {x xs ys n m}
      (key : UsesKey i x)
      (time : HandleMessage.RISCV64.Charges cost.dispatch (c.handler i x s)
        (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) s l 24
          (HandleMessage.messageBody (plaintext i x)) (HandleMessage.reference (plaintext i x).data.toList)) (xs.zip ys) n m) :
      Charge cost c c' i j (.child .dispatch) (.dispatch xs,.dispatch ys) n m

inductive Charges (cost : Costs) (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) : List (Part Access) → Machine × Machine → List (Event × Event) → Machine × Machine → Nat → Nat → Prop where
  | nil {v} : Charges cost c c' i j [] v [] v 0 0
  | cons {op ops e es n k m q a b v}
      (pair : Coupled c c' i j op a e b)
      (first : Charge cost c c' i j (s := a.1) (s' := a.2) (t := b.1) (t' := b.2) op e n k)
      (rest : Charges cost c c' i j ops b es v m q) :
      Charges cost c c' i j (op::ops) a (e::es) v (n+m) (k+q)

theorem equal_time (cost : Costs) {ops a b trace}
    (both : Chain (Coupled c c' i j) ops a trace b) :
    ∃ n, Charges cost c c' i j ops a trace b n n := by
  induction both with
  | nil => exact ⟨0,.nil⟩
  | cons one _ ih =>
    obtain ⟨_,rest⟩ := ih
    cases one.2.2 with
    | native => exact ⟨_,.cons one .native rest⟩
    | probe => exact ⟨_,.cons one .probe rest⟩
    | node => exact ⟨_,.cons one .node rest⟩
    | sender => exact ⟨_,.cons one .sender rest⟩
    | recipient => exact ⟨_,.cons one .recipient rest⟩
    | derive => exact ⟨_,.cons one .derive rest⟩
    | put => exact ⟨_,.cons one .put rest⟩
    | add => exact ⟨_,.cons one .add rest⟩
    | equal => exact ⟨_,.cons one .equal rest⟩
    | decode left right => exact ⟨_,.cons one (.decode left right) rest⟩
    | verify left right => exact ⟨_,.cons one (.verify left right) rest⟩
    | dispatch key _ _ _ _ agree =>
      obtain ⟨_,time⟩ := agree.2.2.2.2 cost.dispatch
      exact ⟨_,.cons one (.dispatch key time) rest⟩
    | @decrypt s s' t t' xs ys agree =>
      have eq : xs = ys := agree
      have charge := Charge.decrypt (cost := cost) (c := c) (c' := c') (i := i) (j := j)
        (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      rw [congrArg cost.decrypt eq] at charge
      exact ⟨_,.cons one charge rest⟩

end Discv5.OnHandshake.RISCV64
