import ImportedProofs.Discv5OnMessagePacket.ARM64Together

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open RequestDispatch (Chain)
open Crypto.ARM64.Imported (InstructionObservation)
open PacketEncode.ARM64 (fixedRegs)


variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

variable {other s' t' : State} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver l code d' b' other} {j : Input} {k : Nat} {e f : Event}

structure Costs where
  native : List Access → Nat
  session : List SessionFind.ARM64.Access → Nat
  decrypt : List InstructionObservation → Nat
  dispatch : HandleMessage.ARM64.Costs
  scan : List ChallengeFind.ARM64.Access → Nat
  create : ChallengeNew.ARM64.PublicTrace → Nat
  send : SendWhoareyou.ARM64.Transcript → Nat

inductive Charge (cost : Costs) (c : Driver l code d b initial) (i : Input)
    {s s' t t' : State} :
    Part Access → Event × Event → Nat → Nat → Prop where
  | native {xs ys} :
      Charge cost c i (.native xs) (.native xs,.native ys) (cost.native xs) (cost.native ys)
  | session {xs ys} :
      Charge cost c i .session (.session xs,.session ys) (cost.session xs) (cost.session ys)
  | decrypt {k xs ys} :
      Charge cost c i (.decrypt k) (.decrypt xs,.decrypt ys) (cost.decrypt xs) (cost.decrypt ys)
  | dispatch {k xs ys n m}
      (time : HandleMessage.ARM64.Charges cost.dispatch (c.handler k s)
        (HandleMessage.ARM64.parts s l 24
        (HandleMessage.messageBody (plaintext i k)) (HandleMessage.reference (plaintext i k).data.toList)) (xs.zip ys) n m) :
      Charge cost c i (.dispatch k) (.dispatch xs,.dispatch ys) n m
  | scan {pass xs ys} :
      Charge cost c i (.scan pass) (.scan xs,.scan ys) (cost.scan xs) (cost.scan ys)
  | create {k xs ys} :
      Charge cost c i (.create k) (.create xs,.create ys) (cost.create (ChallengeNew.ARM64.publicTrace xs)) (cost.create (ChallengeNew.ARM64.publicTrace ys))
  | send {k issue xs ys} :
      Charge cost c i (.send k issue) (.send xs,.send ys) (cost.send xs) (cost.send ys)

inductive Charges (cost : Costs) (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (i j : Input) : List (Part Access) → State × State → List (Event × Event) → State × State → Nat → Nat → Prop where
  | nil {v} : Charges cost c c' i j [] v [] v 0 0
  | cons {op ops e es n k m q a b v}
      (pair : Coupled c c' i j op a e b)
      (first : Charge cost c i (s := a.1) (s' := a.2) (t := b.1) (t' := b.2) op e n k)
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
    | session => exact ⟨_,.cons one .session rest⟩
    | scan => exact ⟨_,.cons one .scan rest⟩
    | dispatch agree =>
      obtain ⟨_,time⟩ := agree.2.2.2.2 cost.dispatch
      exact ⟨_,.cons one (.dispatch time) rest⟩
    | @decrypt s s' t t' k xs ys agree =>
      have eq : xs = ys := agree
      have charge := Charge.decrypt (cost := cost) (c := c) (i := i) (k := k)
        (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      have time := congrArg cost.decrypt eq
      rw [time] at charge
      exact ⟨_,.cons one charge rest⟩
    | @send s s' t t' k issue xs ys agree =>
      have eq : xs = ys := agree.1
      have charge := Charge.send (cost := cost) (c := c) (i := i) (k := k)
        (issue := issue) (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      have time := congrArg cost.send eq
      rw [time] at charge
      exact ⟨_,.cons one charge rest⟩
    | @create s s' t t' k xs ys agree =>
      have eq : (ChallengeNew.ARM64.publicTrace xs) = (ChallengeNew.ARM64.publicTrace ys) := agree.1
      have charge := Charge.create (cost := cost) (c := c) (i := i) (k := k)
        (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      have time := congrArg cost.create eq
      rw [time] at charge
      exact ⟨_,.cons one charge rest⟩

end Discv5.OnMessagePacket.ARM64
