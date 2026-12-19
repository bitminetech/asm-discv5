import ImportedProofs.Discv5OnHandshake.RISCV64Routing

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

open PacketEncode.RISCV64 (fixedRegs)

/-- The handler contract can allow multiple executions. Every one must
    rejoin the epilogue with its settlement and caller frame intact. -/
theorem dispatch_cons {m : Machine} {q : Pointers} {j : SessionKeys} {ys}
    {rest : List (Part Access)} {post : Machine → Prop}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (held : ∀ a, (OnMessagePacket.saves l).Contains a → code a)
    (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .dispatch m) (work : q.work = l.scratch.base)
    (chosen : UsesKey i j) (accepted : authenticated i j)
    (entry : HandleMessage.RISCV64.Boundary (c.handler i j m) (plaintext i j) 24)
    (path : HandleMessage.RISCV64.Execution (c.handler i j m) (plaintext i j) 24 ys u)
    (finish : ∀ t es, HandleMessage.RISCV64.Execution (c.handler i j m) (plaintext i j) 24 es t →
      HandleMessage.RISCV64.Result (c.handler i j m) (HandleMessage.messageBody (plaintext i j))
        (HandleMessage.reference (plaintext i j).data.toList) t →
      HandleMessage.RISCV64.Settlement (c.handler i j m) (plaintext i j) 24 es t →
      Resume (MessageDecrypt.RISCV64.handshakeAddress linked) l q .dispatch t →
      PacketEncode.SameBytes (ramView p m) (ramView p t) (OnMessagePacket.saves l) →
      fixedRegs t = fixedRegs m → Done c i rest t post) :
    Done c i (.child .dispatch :: rest) m post := by
  apply Complete.cons ⟨_,_,.dispatch chosen path⟩
  intro e t one
  cases one with
  | dispatch used run =>
    cases chosen.unique used
    have result := RISCV64.discv5_handle_message.equal.reference
      p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    have abi := RISCV64.discv5_handle_message.equal.abi
      p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    have safe := RISCV64.discv5_handle_message.equal.memorySafety.2
      p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    obtain ⟨_,_,budget⟩ := (RISCV64.discv5_handle_message.equal.termination
      p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry).2 _ t run
    have settled := RISCV64.discv5_handle_message.equal.effects
      p (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .dispatch)) l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    have ptr : stackPointer m = OnMessagePacket.callSP l := by rw [stackPointer,call.sp]; rfl
    have saved := HandleMessage.RISCV64.dispatch_saved (updated_valid valid i j) entry run held ptr
    have back := (HandleMessage.RISCV64.handshake_back call.link abi).resume arch call
    exact ⟨.dispatch call work chosen accepted entry run budget safe settled,
      finish t _ run result settled back saved abi.fixed⟩

end Discv5.OnHandshake.RISCV64
