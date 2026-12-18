import ImportedProofs.Discv5OnMessagePacket.ARM64Compare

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

def MintPair (s s' t t' : State)
    (xs ys : List InstructionObservation) : Prop :=
  (ChallengeNew.ARM64.publicTrace xs = ChallengeNew.ARM64.publicTrace ys) ∧
  (ChallengeNew.SameDisclosedFields (ChallengeNew.ARM64.input s) (ChallengeNew.ARM64.input s') →
    ChallengeNew.ARM64.Disclosed s s' t t')

theorem mint_pair {xs ys} (same : Comparable c c' i j) (seen : Both c c' i j (.create k) s s')
    (left : Audit c i (.create k) s (.create xs) t)
    (right : Audit c' j (.create k) s' (.create ys) t') :
    MintPair s s' t t' xs ys := by
  cases left with
  | create entry path _ _ =>
  cases right with
  | create entry' path' _ _ =>
    have pub := same.create _ _ _ seen
    have link := same.deployment
    rw [← link.sha,← link.randomCalls] at entry'
    refine ⟨(ARM64.discv5_challenge_new.equal.publicTrace _ _ _ _ _ _ _ _
      entry entry' pub path path').1,?_⟩
    intro fields
    exact ARM64.discv5_challenge_new.equal.disclosure _ _ _ _ _ _ _ _
      entry entry' fields path path'

def SendPair
    (i j : Input) (k : Nat) (issue : Bool) (s s' t t' : State)
    (xs ys : SendWhoareyou.ARM64.Transcript) : Prop :=
  xs = ys ∧
  SendWhoareyou.ARM64.disclosureFrame s t (outgoing i k issue) ∧
  SendWhoareyou.ARM64.disclosureFrame s' t' (outgoing j k issue)

theorem send_pair {xs ys issue} (_a : Boundary c i) (_b : Boundary c' j)
    (same : Comparable c c' i j) (seen : Both c c' i j (.send k issue) s s')
    (left : Audit c i (.send k issue) s (.send xs) t)
    (right : Audit c' j (.send k issue) s' (.send ys) t') :
    SendPair i j k issue s s' t t' xs ys := by
  cases left with
  | send entry path _ _ =>
  cases right with
  | send entry' path' _ _ =>
    have pub := same.send _ _ _ _ seen
    have link := same.deployment
    have first := ARM64.discv5_send_whoareyou.equal.disclosure _ _ _ _ _ _ _ _ _ entry path
    have second := ARM64.discv5_send_whoareyou.equal.disclosure _ _ _ _ _ _ _ _ _ entry' path'
    refine ⟨?_,first,second⟩
    rw [← link.sendCopy,← link.ctr,← link.queue,← link.sendCalls,← same.visible.capacity] at entry'
    rw [← link.sendCopy,← link.ctr,← link.queue,← link.sendCalls] at path'
    exact ARM64.discv5_send_whoareyou.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ _
      entry entry' pub path path'

end Discv5.OnMessagePacket.ARM64
