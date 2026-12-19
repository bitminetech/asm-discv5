import ImportedProofs.Discv5OnHandshake.SignedAt
import ImportedProofs.Discv5OnHandshake.RISCV64Comparability

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {e f : Event}

def DispatchPair (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) (x y : SessionKeys) (s s' t t' : Machine)
    (xs ys : List HandleMessage.RISCV64.Event) : Prop :=
  xs.length = ys.length ∧
  xs.flatMap HandleMessage.RISCV64.Event.localOps = ys.flatMap HandleMessage.RISCV64.Event.localOps ∧
  Chain (HandleMessage.RISCV64.Coupled (c.handler i x s) (c'.handler j y s'))
    (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) s l 24
        (HandleMessage.messageBody (plaintext i x)) (HandleMessage.reference (plaintext i x).data.toList)) (s,s') (xs.zip ys) (t,t') ∧
  HandleMessage.RISCV64.Disclosure (c.handler i x s) (c'.handler j y s') (plaintext i x) 24 xs ys t t' ∧
  ∀ cost : HandleMessage.RISCV64.Costs, ∃ n, HandleMessage.RISCV64.Charges cost (c.handler i x s)
    (HandleMessage.RISCV64.parts (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) s l 24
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
    obtain ⟨length,ops,calls⟩ := RISCV64.discv5_handle_message.equal.publicTrace
      p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code (updated d i x) (updated d' j y) _ _ s s'
      (c.handler i x s) (c'.handler j y s') (plaintext i x) 24 entry entry' publicArgs _ _ t t' path path'
    refine ⟨length,ops,calls,?_,?_⟩
    · exact RISCV64.discv5_handle_message.equal.disclosure
        p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code (updated d i x) (updated d' j y) _ _ s s'
        (c.handler i x s) (c'.handler j y s') (plaintext i x) 24 entry entry' publicArgs _ _ t t' path path'
    · exact RISCV64.discv5_handle_message.equal.timing
        p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code (updated d i x) (updated d' j y) _ _ s s'
        (c.handler i x s) (c'.handler j y s') (plaintext i x) 24 entry entry' publicArgs _ _ t t' path path'

end Discv5.OnHandshake.RISCV64
