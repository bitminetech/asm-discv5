import ImportedProofs.Discv5OnMessagePacket.X86_64Together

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


variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver auth l code d' b' other} {j : Input} {k : Nat} {e f : Event}

structure Costs where
  native : List Access → Nat
  session : List SessionFind.X86_64.Access → Nat
  decrypt : List MessageDecrypt.X86_64.PublicEvent → Nat
  dispatch : HandleMessage.X86_64.Costs
  scan : List ChallengeFind.X86_64.Access → Nat
  create : List ChallengeNew.X86_64.PublicEvent → Nat
  send : List SendWhoareyou.X86_64.PublicEvent → Nat

inductive Charge (cost : Costs) (c : Driver auth l code d b initial) (i : Input)
    {s s' t t' : Cpu} :
    Part Access → Event × Event → Nat → Nat → Prop where
  | native {xs ys} :
      Charge cost c i (.native xs) (.native xs,.native ys) (cost.native xs) (cost.native ys)
  | session {xs ys} :
      Charge cost c i .session (.session xs,.session ys) (cost.session xs) (cost.session ys)
  | decrypt {k xs ys} :
      Charge cost c i (.decrypt k) (.decrypt xs,.decrypt ys) (cost.decrypt (xs.map MessageDecrypt.X86_64.observation)) (cost.decrypt (ys.map MessageDecrypt.X86_64.observation))
  | dispatch {k xs ys n m}
      (time : HandleMessage.X86_64.Charges cost.dispatch (c.handler k s)
        (HandleMessage.X86_64.parts s l 24
        (HandleMessage.messageBody (plaintext i k)) (HandleMessage.reference (plaintext i k).data.toList)) (xs.zip ys) n m) :
      Charge cost c i (.dispatch k) (.dispatch xs,.dispatch ys) n m
  | scan {pass xs ys} :
      Charge cost c i (.scan pass) (.scan xs,.scan ys) (cost.scan xs) (cost.scan ys)
  | create {k xs ys} :
      Charge cost c i (.create k) (.create xs,.create ys) (cost.create xs) (cost.create ys)
  | send {k issue xs ys} :
      Charge cost c i (.send k issue) (.send xs,.send ys) (cost.send (xs.map SendWhoareyou.X86_64.NativeEvent.publicView)) (cost.send (ys.map SendWhoareyou.X86_64.NativeEvent.publicView))

inductive Charges (cost : Costs) (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other)
    (i j : Input) : List (Part Access) → Cpu × Cpu → List (Event × Event) → Cpu × Cpu → Nat → Nat → Prop where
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
      have eq : (xs.map MessageDecrypt.X86_64.observation) = (ys.map MessageDecrypt.X86_64.observation) := agree
      have charge := Charge.decrypt (cost := cost) (c := c) (i := i) (k := k)
        (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      have time := congrArg cost.decrypt eq
      rw [time] at charge
      exact ⟨_,.cons one charge rest⟩
    | @send s s' t t' k issue xs ys agree =>
      have eq : (xs.map SendWhoareyou.X86_64.NativeEvent.publicView) = (ys.map SendWhoareyou.X86_64.NativeEvent.publicView) := agree.1
      have charge := Charge.send (cost := cost) (c := c) (i := i) (k := k)
        (issue := issue) (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      have time := congrArg cost.send eq
      rw [time] at charge
      exact ⟨_,.cons one charge rest⟩
    | @create s s' t t' k xs ys agree =>
      have eq : xs = ys := agree.1
      have charge := Charge.create (cost := cost) (c := c) (i := i) (k := k)
        (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      have time := congrArg cost.create eq
      rw [time] at charge
      exact ⟨_,.cons one charge rest⟩

end Discv5.OnMessagePacket.X86_64
