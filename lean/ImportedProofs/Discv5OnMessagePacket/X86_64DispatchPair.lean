import ImportedProofs.Discv5OnMessagePacket.X86_64AnswerPair
import ImportedProofs.Discv5OnMessagePacket.PairSuffix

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

def DispatchPair (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other)
    (i : Input) (k : Nat) (s s' t t' : Cpu)
    (xs ys : List HandleMessage.X86_64.Event) : Prop :=
  xs.length = ys.length ∧
  xs.flatMap HandleMessage.X86_64.Event.localOps = ys.flatMap HandleMessage.X86_64.Event.localOps ∧
  Chain (HandleMessage.X86_64.Coupled (c.handler k s) (c'.handler k s'))
    (HandleMessage.X86_64.parts s l 24
        (HandleMessage.messageBody (plaintext i k)) (HandleMessage.reference (plaintext i k).data.toList)) (s,s') (xs.zip ys) (t,t') ∧
  HandleMessage.X86_64.Disclosure (c.handler k s) (c'.handler k s') (plaintext i k) 24 xs ys t t' ∧
  ∀ cost : HandleMessage.X86_64.Costs, ∃ n, HandleMessage.X86_64.Charges cost (c.handler k s)
    (HandleMessage.X86_64.parts s l 24
        (HandleMessage.messageBody (plaintext i k)) (HandleMessage.reference (plaintext i k).data.toList)) (xs.zip ys) n n

theorem dispatch_pair {xs ys} (a : Boundary c i)
    (same : Comparable c c' i j) (seen : Both c c' i j (.dispatch k) s s')
    (left : Audit c i (.dispatch k) s (.dispatch xs) t)
    (right : Audit c' j (.dispatch k) s' (.dispatch ys) t') :
    DispatchPair c c' i k s s' t t' xs ys := by
  obtain ⟨bytes,choice⟩ := dispatch_decision seen.member
  obtain ⟨hit,ok,_⟩ := (dispatch_iff (Classical.choice a.decoded) bytes).mp choice
  have clear := same.visible.message k hit ok
  have publicArgs := same.dispatch _ _ _ seen
  cases left with
  | dispatch entry path _ _ _ =>
  cases right with
  | dispatch entry' path' _ _ _ =>
    rw [← clear] at entry' path'
    obtain ⟨length,ops,calls⟩ := X86_64.discv5_handle_message.equal.publicTrace
      auth l code (refreshed d k) (refreshed d' k) _ _ s s'
      (c.handler k s) (c'.handler k s') (plaintext i k) 24 entry entry' publicArgs _ _ t t' path path'
    refine ⟨length,ops,calls,?_,?_⟩
    · exact X86_64.discv5_handle_message.equal.disclosure
        auth l code (refreshed d k) (refreshed d' k) _ _ s s'
        (c.handler k s) (c'.handler k s') (plaintext i k) 24 entry entry' publicArgs _ _ t t' path path'
    · exact X86_64.discv5_handle_message.equal.timing
        auth l code (refreshed d k) (refreshed d' k) _ _ s s'
        (c.handler k s) (c'.handler k s') (plaintext i k) 24 entry entry' publicArgs _ _ t t' path path'

end Discv5.OnMessagePacket.X86_64
