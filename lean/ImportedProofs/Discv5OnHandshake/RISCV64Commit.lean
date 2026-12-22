import ImportedProofs.Discv5OnHandshake.RISCV64Route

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


open Discv5.Bucket.RISCV64 (word_regs)
open PacketEncode.RISCV64 (fixedRegs)

variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}

theorem complete_consume (env : Boundary c i)
    (x : Progress c i (.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).consume j) :: .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).route :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src) t)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .put) t)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (before : Pending l i (ramView p initial) (ramView p s))
    (write : Installed l i k (ramView p s) (ramView p t))
    (accepted : Committed l d i j src k (ramView p t)) :
    Done c i (.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).consume j) :: .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).route :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src) t (Result c i) := by
  have dec := Classical.choice env.decoded
  have bound := (matching ((accepted_iff dec).mp accepted.decision).challenge).1
  obtain ⟨path,pc,cleared⟩ := pos.consume env.valid bound slot
    (env.host.platform.region _ x.visit) (env.host.markerMap j bound)
    (env.host.consume t q j x.visit bound pos)
  have seg := native_segment (c := c) (i := i) path
    (.store ((challengeSlot l j).base + 64#64) 0 (by
      apply kept_put _ .PC _ rfl
      refine ⟨?_,rfl,rfl,rfl,rfl⟩
      intro r hr
      rw [Bucket.RISCV64.word_regs]
      exact (kept_put (.refl _) .nextPC _ rfl).registers r hr)
      (by exact ⟨_,List.Mem.head _,rfl⟩) rfl)
  have y := Progress.advance (more := .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).route :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src)
    x seg (cleared.saved env.valid bound) (by
      simp (disch := decide) only [fixedRegs,consumeState,storedWord,word_regs,read_put_other])
  have after := accepted.consume env.valid dec env.reply (cleared.frame bound)
  exact Block.prepend seg (complete_route env y pc work flag after
    (Updated.prepare ⟨_,_,before,write,cleared⟩))

theorem complete_put (env : Boundary c i)
    (x : Progress c i (.child .put :: (.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).consume j) :: .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).route :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src)) s)
    (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .put s)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (before : Pending l i (ramView p initial) (ramView p s))
    (authz : Authorized l d i j src k (ramView p s)) :
    Done c i (.child .put :: (.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).consume j) :: .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).route :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src)) s (Result c i) := by
  have host := env.host.put s q x.visit call
  obtain ⟨entry,t,events,path,limit,back,fixed,_,write⟩ :=
    install env.valid env.arch call work authz.cache authz.key host
  have seg := put_segment (c := c) call work authz.cache entry path limit
  have y := Progress.advance (more := (.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).consume j) :: .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).route :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src)) x seg write.frame fixed
  have pc := back.position
  have accepted := authz.commit env.valid (Classical.choice env.decoded) env.reply write
  exact Block.prepend seg (complete_consume (s := s) env y pc work slot flag before write accepted)

end Discv5.OnHandshake.RISCV64
