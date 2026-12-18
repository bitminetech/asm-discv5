import ImportedProofs.Discv5OnMessagePacket.RISCV64AnswerPair
import ImportedProofs.Discv5OnMessagePacket.PairSuffix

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

def DispatchPair (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i : Input) (k : Nat) (s s' t t' : Machine)
    (xs ys : List HandleMessage.RISCV64.Event) : Prop :=
  xs.length = ys.length ∧
  xs.flatMap HandleMessage.RISCV64.Event.localOps = ys.flatMap HandleMessage.RISCV64.Event.localOps ∧
  Chain (HandleMessage.RISCV64.Coupled (c.handler k s) (c'.handler k s'))
    (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) s l 24
        (HandleMessage.messageBody (plaintext i k)) (HandleMessage.reference (plaintext i k).data.toList)) (s,s') (xs.zip ys) (t,t') ∧
  HandleMessage.RISCV64.Disclosure (c.handler k s) (c'.handler k s') (plaintext i k) 24 xs ys t t' ∧
  ∀ cost : HandleMessage.RISCV64.Costs, ∃ n, HandleMessage.RISCV64.Charges cost (c.handler k s)
    (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) s l 24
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
    obtain ⟨length,ops,calls⟩ := RISCV64.discv5_handle_message.equal.publicTrace
      p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code (refreshed d k) (refreshed d' k) _ _ s s'
      (c.handler k s) (c'.handler k s') (plaintext i k) 24 entry entry' publicArgs _ _ t t' path path'
    refine ⟨length,ops,calls,?_,?_⟩
    · exact RISCV64.discv5_handle_message.equal.disclosure
        p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code (refreshed d k) (refreshed d' k) _ _ s s'
        (c.handler k s) (c'.handler k s') (plaintext i k) 24 entry entry' publicArgs _ _ t t' path path'
    · exact RISCV64.discv5_handle_message.equal.timing
        p (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .dispatch)) l code (refreshed d k) (refreshed d' k) _ _ s s'
        (c.handler k s) (c'.handler k s') (plaintext i k) 24 entry entry' publicArgs _ _ t t' path path'

end Discv5.OnMessagePacket.RISCV64
