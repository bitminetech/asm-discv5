import ImportedProofs.Discv5OnHandshake.RISCV64Lookup
import ImportedProofs.Discv5OnHandshake.RISCV64Reserve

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


variable {q : Pointers} {j : Nat}

theorem complete_length (env : Boundary c i)
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).count :: (if i.record.size = 0 then (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).table i j else (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).record i j)) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q 24 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = 0)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (matched : Matched l d i j c.offset (ramView p s))
    (search : Searchable l i (ramView p s)) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).count :: (if i.record.size = 0 then (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).table i j else (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).record i j)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  have read : (ramView p s).read64 (q.work + 352) =
      (ramView p s).read64 (l.scratch.base + 352) := by rw [work]
  obtain ⟨path,pc,memory,kept⟩ := pos.checkLength
    (env.host.platform.region _ x.visit) read
    (by rw [work]; exact fun t h e => (env.host.reads _ x.visit t h e).1)
  rw [work] at path
  obtain ⟨after,same⟩ := x.localStep path memory kept
  refine Block.prepend (more := (if i.record.size = 0 then (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).table i j else (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).record i j)) (native_segment path (.same memory kept)) ?_
  rw [record_branch matched dec] at pc
  rw [← same] at prior matched search
  by_cases empty : i.record.size = 0
  · rw [if_pos empty] at pc after ⊢
    exact complete_table env after pc work state slot flag prior matched search empty
  · rw [if_neg empty] at pc after ⊢
    exact complete_record env after pc work state slot prior matched empty

theorem complete_select (env : Boundary c i)
    (x : Progress c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).select i j) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q 22 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (matched : Matched l d i j c.offset (ramView p s))
    (search : Searchable l i (ramView p s))
    (actual : s.regs.get? .x10 = some (challengeSlot l j).base) :
    Done c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).select i j) s (Result c i) := by
  unfold Plan.select at x ⊢
  obtain ⟨path,pc,memory,kept⟩ := pos.keepSlot
    (env.host.platform.region _ x.visit) actual
  obtain ⟨after,same⟩ := x.localStep path memory kept
  rw [← same] at prior matched search
  have done := complete_length env after pc work state rfl rfl prior matched search
  exact Block.prepend (native_segment path (.same memory kept)) done

end Discv5.OnHandshake.RISCV64
