import ImportedProofs.Discv5OnHandshake.ARM64Together

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

variable {other s' t' : State} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver l code d' b' other} {j : Input} {e f : Event}


/-- Costs are functions of public architectural observations. For services
    with auxiliary annotations use the certified common access report. -/
structure Costs where
  native : List Access → Nat
  probe : List ChallengeFind.ARM64.Access → Nat
  decode : List InstructionObservation → Nat
  equal : List Model.ByteEqual.ARM64.Observation → Nat
  node : List NodeFind.ARM64.Access → Nat
  verify : List InstructionObservation → Nat
  copy : List Discv5.Copy.ARM64.Observation → Nat
  derive : List InstructionObservation → Nat
  decrypt : List InstructionObservation → Nat
  put : List SessionPut.ARM64.Access → Nat
  add : List NodeAdd.ARM64.Event → Nat
  dispatch : HandleMessage.ARM64.Costs

inductive Charge (cost : Costs) (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (i j : Input) {s s' t t' : State} :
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
  | verify {xs ys} :
      Charge cost c c' i j (.child .verify) (.verify xs,.verify ys) (cost.verify xs) (cost.verify ys)
  | decode {xs ys} :
      Charge cost c c' i j (.child .decode) (.decode xs,.decode ys) (cost.decode xs) (cost.decode ys)
  | equal {xs ys} :
      Charge cost c c' i j (.child .equal) (.equal xs,.equal ys) (cost.equal xs) (cost.equal ys)
  | decrypt {xs ys} :
      Charge cost c c' i j (.child .openMessage) (.decrypt xs,.decrypt ys)
        (cost.decrypt xs) (cost.decrypt ys)
  | dispatch {x xs ys n m}
      (key : UsesKey i x)
      (time : HandleMessage.ARM64.Charges cost.dispatch (c.handler i x s)
        (HandleMessage.ARM64.parts s l 24
          (HandleMessage.messageBody (plaintext i x)) (HandleMessage.reference (plaintext i x).data.toList)) (xs.zip ys) n m) :
      Charge cost c c' i j (.child .dispatch) (.dispatch xs,.dispatch ys) n m

inductive Charges (cost : Costs) (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (i j : Input) : List (Part Access) → State × State → List (Event × Event) → State × State → Nat → Nat → Prop where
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
    | verify => exact ⟨_,.cons one .verify rest⟩
    | decode => exact ⟨_,.cons one .decode rest⟩
    | equal => exact ⟨_,.cons one .equal rest⟩
    | dispatch key _ _ _ _ agree =>
      obtain ⟨_,time⟩ := agree.2.2.2.2 cost.dispatch
      exact ⟨_,.cons one (.dispatch key time) rest⟩
    | @decrypt s s' t t' xs ys agree =>
      have eq : xs = ys := agree
      have charge := Charge.decrypt (cost := cost) (c := c) (c' := c') (i := i) (j := j)
        (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      rw [congrArg cost.decrypt eq] at charge
      exact ⟨_,.cons one charge rest⟩

end Discv5.OnHandshake.ARM64
