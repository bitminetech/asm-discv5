import ImportedProofs.Discv5OnMessagePacket.ARM64AnswerPair
import ImportedProofs.Discv5OnMessagePacket.PairSuffix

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

def DispatchPair (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (i : Input) (k : Nat) (s s' t t' : State)
    (xs ys : List HandleMessage.ARM64.Event) : Prop :=
  xs.length = ys.length ∧
  xs.flatMap HandleMessage.ARM64.Event.localOps = ys.flatMap HandleMessage.ARM64.Event.localOps ∧
  Chain (HandleMessage.ARM64.Coupled (c.handler k s) (c'.handler k s'))
    (HandleMessage.ARM64.parts s l 24
        (HandleMessage.messageBody (plaintext i k)) (HandleMessage.reference (plaintext i k).data.toList)) (s,s') (xs.zip ys) (t,t') ∧
  HandleMessage.ARM64.Disclosure (c.handler k s) (c'.handler k s') (plaintext i k) 24 xs ys t t' ∧
  ∀ cost : HandleMessage.ARM64.Costs, ∃ n, HandleMessage.ARM64.Charges cost (c.handler k s)
    (HandleMessage.ARM64.parts s l 24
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
    obtain ⟨length,ops,calls⟩ := ARM64.discv5_handle_message.equal.publicTrace
      l code (refreshed d k) (refreshed d' k) _ _ s s'
      (c.handler k s) (c'.handler k s') (plaintext i k) 24 entry entry' publicArgs _ _ t t' path path'
    refine ⟨length,ops,calls,?_,?_⟩
    · exact ARM64.discv5_handle_message.equal.disclosure
        l code (refreshed d k) (refreshed d' k) _ _ s s'
        (c.handler k s) (c'.handler k s') (plaintext i k) 24 entry entry' publicArgs _ _ t t' path path'
    · exact ARM64.discv5_handle_message.equal.timing
        l code (refreshed d k) (refreshed d' k) _ _ s s'
        (c.handler k s) (c'.handler k s') (plaintext i k) 24 entry entry' publicArgs _ _ t t' path path'

end Discv5.OnMessagePacket.ARM64
