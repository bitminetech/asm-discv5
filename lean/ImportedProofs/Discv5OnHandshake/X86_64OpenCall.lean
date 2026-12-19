import ImportedProofs.Discv5OnHandshake.X86_64Commit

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
open OnMessagePacket (OpenKeep)

variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}

theorem run_decrypt (env : Boundary c i)
    (visit : Visited c i s)
    (call : AtChild initial.rip l q .openMessage s)
    (work : q.work = l.scratch.base) (key : UsesKey i k)
    (cipher : Encrypted l i c.offset k (byteView s.mem)) :
    ∃ t value, Segment c i [.child .openMessage] s t ∧
      Resume initial.rip l q .openMessage t ∧
      fixedRegs t = fixedRegs s ∧ OpenKeep l (byteView s.mem) (byteView t.mem) ∧
      t.regs.rax = value ∧
      Outcome l i k value (byteView t.mem) := by
  have dec := Classical.choice env.decoded
  have host := env.host.decrypt s q visit call
  obtain ⟨entry,t,events,path,bound,_,safe,answer,back,frame,fixed⟩ :=
    MessageDecrypt.X86_64.handshake_open c.decryptCopy c.gcm c.copyWord c.gcmWord c.openAuthority s
      call env.valid env.arch work dec cipher (env.host.platform.valid _) host
  exact ⟨t,t.regs.rax,decrypt_segment env.host.images call work key entry path back.pc bound safe,
    back,fixed,frame,rfl,answer⟩

end Discv5.OnHandshake.X86_64
