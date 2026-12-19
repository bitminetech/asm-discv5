import ImportedProofs.Discv5OnHandshake.RISCV64Copies
import ImportedProofs.Discv5OnHandshake.RISCV64Kdf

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


variable {q : Pointers} {j : Nat} {src : Source}

theorem complete_derive (env : Boundary c i)
    (x : Progress c i (.child .derive :: (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derived ::
      keyStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src (DeriveKeys.reference (derivation i j)))) s)
    (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = sourceFlag src)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (signed : Signed l d i j c.offset src (ramView p s))
    (data : (keyBuffers l j).input (ramView p s) = derivation i j) :
    Done c i (.child .derive :: (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derived ::
      keyStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src (DeriveKeys.reference (derivation i j)))) s (Result c i) := by
  obtain ⟨t,value,seg,back,fixed,actual,answer⟩ :=
    run_derive env x.visit call work state slot signed data
  have y := Progress.advance (more := (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derived ::
      keyStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src (DeriveKeys.reference (derivation i j)))) x seg answer.frame fixed
  have pc := back.position
  have done := complete_key (s := s) env rfl y pc work slot flag prior signed actual answer
  exact Block.prepend seg done

theorem complete_copies (env : Boundary c i)
    (x : Progress c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derive i j src) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (entrySite .sender) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = sourceFlag src)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (signed : Signed l d i j c.offset src (ramView p s)) :
    Done c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derive i j src) s (Result c i) := by
  rw [copies_plan] at x ⊢
  let tail : List (Part Access) := .child .derive :: (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derived ::
      keyStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src (DeriveKeys.reference (derivation i j)))
  let rest : List (Part Access) := .child .recipient :: .native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call .derive) :: tail
  have head : Awaiting c i (.child .sender :: .native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call .recipient) :: rest) q .sender s :=
    ⟨x,pos.pc,pos.sp,pos.ctx⟩
  obtain ⟨m,t,one,second,first,copy1⟩ := copy_sender env head work state
  obtain ⟨n,u,two,third,middle,copy2⟩ := copy_recipient (more := tail) env second work state
  obtain ⟨v,launch,entered,call,finish⟩ := third.invoke env.valid env.arch env.host.platform
  obtain ⟨ready,data⟩ := signed.prepare env.valid (Classical.choice env.decoded) env.reply
    first copy1 middle copy2 finish
  have keep := ((((intact_before env.valid first).trans
    (copy1.preserved env.valid).toBeforeOpen).trans (intact_before env.valid middle)).trans
    (copy2.preserved env.valid).toBeforeOpen).trans (intact_before env.valid finish)
  have next := complete_derive env entered call work state slot flag
    (prior.advance env.valid keep.toUnchanged) ready data
  have done := Block.prepend one (Block.prepend two (Block.prepend launch next))
  exact done

end Discv5.OnHandshake.RISCV64
