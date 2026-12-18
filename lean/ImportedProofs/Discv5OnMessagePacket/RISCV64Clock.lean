import ImportedProofs.Discv5OnMessagePacket.RISCV64Together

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


variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {k : Nat} {e f : Event}

structure Costs where
  native : List Access → Nat
  session : List SessionFind.RISCV64.Access → Nat
  decrypt : List Crypto.RISCV64.Access → Nat
  dispatch : HandleMessage.RISCV64.Costs
  scan : List ChallengeFind.RISCV64.Access → Nat
  create : ChallengeNew.RISCV64.Observation → Nat → Nat
  send : SendWhoareyou.RISCV64.Observation → Nat

inductive Charge (cost : Costs) (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other) (i : Input)
    {s s' t t' : Machine} :
    Part Access → Event × Event → Nat → Nat → Prop where
  | native {xs ys} :
      Charge cost c c' i (.native xs) (.native xs,.native ys) (cost.native xs) (cost.native ys)
  | session {xs ys} :
      Charge cost c c' i .session (.session xs,.session ys) (cost.session xs) (cost.session ys)
  | decrypt {k xs ys} :
      Charge cost c c' i (.decrypt k) (.decrypt xs,.decrypt ys) (cost.decrypt xs) (cost.decrypt ys)
  | dispatch {k xs ys n m}
      (time : HandleMessage.RISCV64.Charges cost.dispatch (c.handler k s)
        (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) s l 24
        (HandleMessage.messageBody (plaintext i k)) (HandleMessage.reference (plaintext i k).data.toList)) (xs.zip ys) n m) :
      Charge cost c c' i (.dispatch k) (.dispatch xs,.dispatch ys) n m
  | scan {pass xs ys} :
      Charge cost c c' i (.scan pass) (.scan xs,.scan ys) (cost.scan xs) (cost.scan ys)
  | create {k xs ys u v}
      (left : ChallengeNew.RISCV64.Observed (layout := c.mintLayout) (ordinary := c.mintRAM)
        (fun _ => none) p c.mintCopy c.mintStore linked (c.mintCPU s) s t xs u)
      (right : ChallengeNew.RISCV64.Observed (layout := c'.mintLayout) (ordinary := c'.mintRAM)
        (fun _ => none) p c'.mintCopy c'.mintStore linked (c'.mintCPU s') s' t' ys v) :
      Charge cost c c' i (.create k) (.create xs,.create ys)
        (cost.create u xs.length) (cost.create v ys.length)
  | send {k issue xs ys} :
      Charge cost c c' i (.send k issue) (.send xs,.send ys) (cost.send xs) (cost.send ys)

inductive Charges (cost : Costs) (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) : List (Part Access) → Machine × Machine → List (Event × Event) → Machine × Machine → Nat → Nat → Prop where
  | nil {v} : Charges cost c c' i j [] v [] v 0 0
  | cons {op ops e es n k m q a b v}
      (pair : Coupled c c' i j op a e b)
      (first : Charge cost c c' i (s := a.1) (s' := a.2) (t := b.1) (t' := b.2) op e n k)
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
      have charge := Charge.decrypt (cost := cost) (c := c) (c' := c') (i := i) (k := k)
        (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      have time := congrArg cost.decrypt eq
      rw [time] at charge
      exact ⟨_,.cons one charge rest⟩
    | @send s s' t t' k issue xs ys agree =>
      have eq : xs = ys := agree.1
      have charge := Charge.send (cost := cost) (c := c) (c' := c') (i := i) (k := k)
        (issue := issue) (s := s) (s' := s') (t := t) (t' := t') (xs := xs) (ys := ys)
      have time := congrArg cost.send eq
      rw [time] at charge
      exact ⟨_,.cons one charge rest⟩
    | @create s s' t t' k xs ys agree =>
      obtain ⟨u,left,right,len,_⟩ := agree.1
      have charge := Charge.create (cost := cost) (c := c) (c' := c') (i := i) (k := k)
        left right
      rw [len] at charge
      exact ⟨_,.cons one charge rest⟩

end Discv5.OnMessagePacket.RISCV64
