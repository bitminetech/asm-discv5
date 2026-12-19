import ImportedProofs.Discv5OnHandshake.X86_64Comparability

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

variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver auth l code d' b' other} {j : Input} {e f : Event}

theorem equal_trace (same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .equal) s s')
    (first : Audit c i (.child .equal) s e t) (second : Audit c' j (.child .equal) s' f t') :
    e = f ∧ ∃ xs, e = .equal xs ∧
      Model.ByteEqual.X86_64.dataReads s xs = Model.ByteEqual.X86_64.dataReads s' xs := by
  cases first with
  | equal call work entry path _ =>
  cases second with
  | equal call' work' entry' path' _ =>
    rw [← same.deployment.start] at call'
    obtain ⟨rfl,reads⟩ := id_pair call call' work work' entry entry' path path'
    exact ⟨rfl,_,rfl,reads⟩

theorem sender_trace (same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .sender) s s')
    (first : Audit c i (.child .sender) s e t) (second : Audit c' j (.child .sender) s' f t') :
    e = f := by
  cases first with
  | sender call work state path =>
  cases second with
  | sender call' work' state' path' =>
    rw [← same.deployment.start] at call' path'
    rw [party_pair (side := .initiator) call call' work state work' state' path path']

theorem recipient_trace (same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .recipient) s s')
    (first : Audit c i (.child .recipient) s e t) (second : Audit c' j (.child .recipient) s' f t') :
    e = f := by
  cases first with
  | recipient call work state path =>
  cases second with
  | recipient call' work' state' path' =>
    rw [← same.deployment.start] at call' path'
    rw [party_pair (side := .recipient) call call' work state work' state' path path']

theorem derive_trace (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .derive) s s')
    (first : Audit c i (.child .derive) s e t) (second : Audit c' j (.child .derive) s' f t') :
    e = f := by
  cases first with
  | derive call work state slot signed path =>
  cases second with
  | derive call' work' state' slot' signed' path' =>
    cases Option.some.inj (signed.found.symm.trans (same.visible.selected.trans signed'.found))
    rw [← same.deployment.start] at call' path'
    rw [← same.deployment.derive] at path'
    have pub := same.visible.derivation_public (Classical.choice a.decoded) (Classical.choice b.decoded) signed
    rw [key_pair call call' work state work' state' slot slot' pub path path']

end Discv5.OnHandshake.X86_64
