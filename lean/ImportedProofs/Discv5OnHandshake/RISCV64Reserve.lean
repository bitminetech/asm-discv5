import ImportedProofs.Discv5OnHandshake.RISCV64ReadRecord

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

variable {q : Pointers} {j : Nat}

theorem complete_record (env : Boundary c i)
    (x : Progress c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).record i j) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q 26 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (matched : Matched l d i j c.offset (ramView p s))
    (present : i.record.size ≠ 0) :
    Done c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).record i j) s (Result c i) := by
  rw [record_plan] at x ⊢
  obtain ⟨path,pc,ready,store⟩ := pos.reserve env.valid work
    (env.host.platform.region _ x.visit) env.host.arenaMap (env.host.reserve _ _ x.visit pos)
  obtain ⟨size,frame,saves⟩ := store.initialize env.valid
  let rest := .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).decoded :: decodeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (ENRDecode.reference 10240 i.record)
  have block := native_segment (c := c) (i := i) path
    (.store ((arena l).base + 0#64) 10240 (by
      apply kept_put _ .PC _ rfl
      refine ⟨?_,rfl,rfl,rfl,rfl⟩
      intro r hr
      rw [Bucket.RISCV64.word_regs]
      exact (kept_put (advance_kept (advance_kept (advance_kept (advance_kept (advance_kept (.refl _) _ .x17 _ rfl) _ .x17 _ rfl) _ .x11 _ rfl) _ .x5 _ rfl) _ .x5 _ rfl) .nextPC _ rfl).registers r hr)
      (by exact ⟨_,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),rfl⟩) rfl)
  have y := Progress.advance (more := (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).invoke .decode ++ rest)
    x block saves (by
      simp (disch := decide) only [fixedRegs,sizeState,storedWord,word_regs,read_put_other,
        reserved,reserveState,advance_other])
  have head : Awaiting c i (.child .decode :: rest) q .decode _ :=
    ⟨y,pc.pc,pc.sp,ready⟩
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have header : (ramView p m).read64 (arena l).base = 10240 :=
    (((stable.scratch env.valid).inside (record_areas env.valid 0 (by decide)).scratch).first
      (by change 8 ≤ 10240; decide)).trans size
  have keep := frame.trans (intact_before env.valid stable)
  have done := complete_decode env entered call work state slot
    (prior.advance env.valid keep.toUnchanged)
    (matched.advance env.valid (Classical.choice env.decoded) env.reply keep) present header
  have full := Block.prepend block (Block.prepend launch done)
  exact full

end Discv5.OnHandshake.RISCV64
