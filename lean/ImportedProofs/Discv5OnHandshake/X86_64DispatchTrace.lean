import ImportedProofs.Discv5OnHandshake.SignedAt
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

def DispatchPair (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other)
    (i j : Input) (x y : SessionKeys) (s s' t t' : Cpu)
    (xs ys : List HandleMessage.X86_64.Event) : Prop :=
  xs.length = ys.length ∧
  xs.flatMap HandleMessage.X86_64.Event.localOps = ys.flatMap HandleMessage.X86_64.Event.localOps ∧
  Chain (HandleMessage.X86_64.Coupled (c.handler i x s) (c'.handler j y s'))
    (HandleMessage.X86_64.parts s l 24
        (HandleMessage.messageBody (plaintext i x)) (HandleMessage.reference (plaintext i x).data.toList)) (s,s') (xs.zip ys) (t,t') ∧
  HandleMessage.X86_64.Disclosure (c.handler i x s) (c'.handler j y s') (plaintext i x) 24 xs ys t t' ∧
  ∀ cost : HandleMessage.X86_64.Costs, ∃ n, HandleMessage.X86_64.Charges cost (c.handler i x s)
    (HandleMessage.X86_64.parts s l 24
        (HandleMessage.messageBody (plaintext i x)) (HandleMessage.reference (plaintext i x).data.toList)) (xs.zip ys) n n

theorem dispatch_trace {xs ys}
    (same : Comparable c c' i j) (seen : Both c c' i j (.child .dispatch) s s')
    (left : Audit c i (.child .dispatch) s (.dispatch xs) t)
    (right : Audit c' j (.child .dispatch) s' (.dispatch ys) t') :
    ∃ x y, UsesKey i x ∧ UsesKey j y ∧ authenticated i x ∧ authenticated j y ∧
      plaintext i x = plaintext j y ∧ DispatchPair c c' i j x y s s' t t' xs ys := by
  cases left with
  | @dispatch _ _ _ x _ _ _ key ok entry path _ _ _ =>
  cases right with
  | @dispatch _ _ _ y _ _ _ key' ok' entry' path' _ _ _ =>
    have clear := same.visible.delivered seen.member key key' ok
    have publicArgs := same.dispatch _ _ _ _ seen key key'
    refine ⟨x,y,key,key',ok,ok',clear,?_⟩
    rw [← clear] at entry' path'
    obtain ⟨length,ops,calls⟩ := X86_64.discv5_handle_message.equal.publicTrace
      auth l code (updated d i x) (updated d' j y) _ _ s s'
      (c.handler i x s) (c'.handler j y s') (plaintext i x) 24 entry entry' publicArgs _ _ t t' path path'
    refine ⟨length,ops,calls,?_,?_⟩
    · exact X86_64.discv5_handle_message.equal.disclosure
        auth l code (updated d i x) (updated d' j y) _ _ s s'
        (c.handler i x s) (c'.handler j y s') (plaintext i x) 24 entry entry' publicArgs _ _ t t' path path'
    · exact X86_64.discv5_handle_message.equal.timing
        auth l code (updated d i x) (updated d' j y) _ _ s s'
        (c.handler i x s) (c'.handler j y s') (plaintext i x) 24 entry entry' publicArgs _ _ t t' path path'

end Discv5.OnHandshake.X86_64
