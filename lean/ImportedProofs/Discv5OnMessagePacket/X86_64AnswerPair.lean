import ImportedProofs.Discv5OnMessagePacket.X86_64Compare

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

def MintPair (s s' t t' : Cpu)
    (xs ys : List ChallengeNew.X86_64.PublicEvent) : Prop :=
  (xs = ys) ∧
  (ChallengeNew.SameDisclosedFields (ChallengeNew.X86_64.input s) (ChallengeNew.X86_64.input s') →
    ChallengeNew.X86_64.Disclosed s s' t t')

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
    rw [← link.sha,← link.shaWord] at entry' path'
    refine ⟨(X86_64.discv5_challenge_new.equal.publicTrace _ _ _ _ _ _ _ _ _ _
      entry entry' pub path path').1,?_⟩
    intro fields
    exact X86_64.discv5_challenge_new.equal.disclosure _ _ _ _ _ _ _ _ _ _
      entry entry' fields path path'

def SendPair
    (i j : Input) (k : Nat) (issue : Bool) (s s' t t' : Cpu)
    (xs ys : List SendWhoareyou.X86_64.NativeEvent) : Prop :=
  xs.map SendWhoareyou.X86_64.NativeEvent.publicView = ys.map SendWhoareyou.X86_64.NativeEvent.publicView ∧
  SendWhoareyou.X86_64.publication s t (outgoing i k issue) ∧
  SendWhoareyou.X86_64.publication s' t' (outgoing j k issue)

theorem send_pair {xs ys issue} (a : Boundary c i) (b : Boundary c' j)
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
    have first := X86_64.discv5_send_whoareyou.equal.disclosure _ _ _ _ _ _ _ a.host.links entry path
    have second := X86_64.discv5_send_whoareyou.equal.disclosure _ _ _ _ _ _ _ b.host.links entry' path'
    refine ⟨?_,first.1,second.1⟩
    rw [← link.sender,← same.visible.capacity] at entry' path'
    exact X86_64.discv5_send_whoareyou.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ a.host.links
      entry entry' pub path path'

end Discv5.OnMessagePacket.X86_64
