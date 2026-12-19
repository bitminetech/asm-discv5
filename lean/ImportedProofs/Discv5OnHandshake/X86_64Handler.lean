import ImportedProofs.Discv5OnHandshake.X86_64Routing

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

open PacketEncode.X86_64 (fixedRegs)

/-- The handler contract can allow multiple executions. Every one must
    rejoin the epilogue with its settlement and caller frame intact. -/
theorem dispatch_cons {m : Cpu} {q : Pointers} {j : SessionKeys} {ys}
    {rest : List (Part Access)} {post : Cpu → Prop}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (held : ∀ a, (OnMessagePacket.saves l).Contains a → code a)
    (call : AtChild initial.rip l q .dispatch m) (work : q.work = l.scratch.base)
    (chosen : UsesKey i j) (accepted : authenticated i j)
    (entry : HandleMessage.X86_64.Boundary (c.handler i j m) (plaintext i j) 24)
    (path : HandleMessage.X86_64.Execution (c.handler i j m) (plaintext i j) 24 ys u)
    (finish : ∀ t es, HandleMessage.X86_64.Execution (c.handler i j m) (plaintext i j) 24 es t →
      HandleMessage.X86_64.Result (c.handler i j m) (HandleMessage.messageBody (plaintext i j))
        (HandleMessage.reference (plaintext i j).data.toList) t →
      HandleMessage.X86_64.Settlement (c.handler i j m) (plaintext i j) 24 es t →
      Resume initial.rip l q .dispatch t →
      PacketEncode.SameBytes (byteView m.mem) (byteView t.mem) (OnMessagePacket.saves l) →
      fixedRegs t = fixedRegs m → Done c i rest t post) :
    Done c i (.child .dispatch :: rest) m post := by
  apply Complete.cons ⟨_,_,.dispatch chosen path⟩
  intro e t one
  cases one with
  | dispatch used run =>
    cases chosen.unique used
    have result := X86_64.discv5_handle_message.equal.reference
      auth l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    have abi := X86_64.discv5_handle_message.equal.abi
      auth l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    have safe := X86_64.discv5_handle_message.equal.memorySafety.2
      auth l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    obtain ⟨_,_,budget⟩ := (X86_64.discv5_handle_message.equal.termination
      auth l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry).2 _ t run
    have settled := X86_64.discv5_handle_message.equal.effects
      auth l code (updated d i j) b m (c.handler i j m) (plaintext i j) 24 entry _ t run
    have saved := HandleMessage.X86_64.dispatch_saved (updated_valid valid i j) entry run held call.sp
    have back := (HandleMessage.X86_64.handshake_back abi).resume arch call
    exact ⟨.dispatch call work chosen accepted entry run budget safe settled,
      finish t _ run result settled back saved abi.fixed⟩

end Discv5.OnHandshake.X86_64
