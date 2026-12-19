import ImportedProofs.Discv5OnHandshake.ARM64Routing

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

open PacketEncode.ARM64 (fixedRegs)

/-- The handler contract can allow multiple executions. Every one must
    rejoin the epilogue with its settlement and caller frame intact. -/
theorem dispatch_cons {m : State} {q : Pointers} {j : SessionKeys} {ys}
    {rest : List (Part Access)} {post : State → Prop}
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (held : ∀ a, (OnMessagePacket.saves l).Contains a → code a)
    (call : AtChild initial.pc l q .dispatch m) (work : q.work = l.scratch.base)
    (chosen : UsesKey i j) (accepted : authenticated i j)
    (entry : HandleMessage.ARM64.Boundary (c.handler i j m) (plaintext i j) 24)
    (path : HandleMessage.ARM64.Execution (c.handler i j m) (plaintext i j) 24 ys u)
    (finish : ∀ t es, HandleMessage.ARM64.Execution (c.handler i j m) (plaintext i j) 24 es t →
      HandleMessage.ARM64.Result (c.handler i j m) (HandleMessage.messageBody (plaintext i j))
        (HandleMessage.reference (plaintext i j).data.toList) t →
      HandleMessage.ARM64.Settlement (c.handler i j m) (plaintext i j) 24 es t →
      Resume initial.pc l q .dispatch t →
      PacketEncode.SameBytes m.mem t.mem (OnMessagePacket.saves l) →
      fixedRegs t = fixedRegs m → Done c i rest t post) :
    Done c i (.child .dispatch :: rest) m post := by
  apply Complete.cons ⟨_,_,.dispatch chosen path⟩
  intro e t one
  cases one with
  | dispatch used run =>
    cases chosen.unique used
    have result := ARM64.discv5_handle_message.equal.reference
      l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    have abi := ARM64.discv5_handle_message.equal.abi
      l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    have safe := ARM64.discv5_handle_message.equal.memorySafety.2
      l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    obtain ⟨_,_,budget⟩ := (ARM64.discv5_handle_message.equal.termination
      l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry).2 _ t run
    have settled := ARM64.discv5_handle_message.equal.effects
      l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    have saved := HandleMessage.ARM64.dispatch_saved (updated_valid valid i j) entry run held call.sp
    have back := (HandleMessage.ARM64.handshake_back abi).resume arch call
    exact ⟨.dispatch call work chosen accepted entry run budget safe settled,
      finish t _ run result settled back saved abi.fixed⟩

end Discv5.OnHandshake.ARM64
