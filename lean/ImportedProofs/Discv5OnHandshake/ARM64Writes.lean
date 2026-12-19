import ImportedProofs.Discv5OnHandshake.ARM64Reads
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

variable {l : Layout} {d : SendMessage.Input} {q : Pointers} {v : Word} {initial s : State}

open OnMessagePacket (challengeSlot marker challenge_slot)

theorem Positioned.reserve (h : Positioned initial l q 19 s)
    (v : l.Valid d) (work : q.work = l.scratch.base) (entry : SaveEntry initial)
    (grant : s.mem.canWrite (arena l).base 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((arena l).base + BitVec.ofNat 64 z)) :
    let t := putWord (reserveState initial.pc s) (sitePC initial.pc (entrySite .decode)) (arena l).base 10240
    Replay initial.pc (continuation initial) s
      (reserveTrace initial.pc ++ sizeTrace initial.pc (arena l).base) t ∧
    Positioned initial l q (entrySite .decode) t ∧ Before q t .decode ∧
    Store l s.mem t.mem (arena l).base 10240 := by
  obtain ⟨a,cur⟩ := reserve_run entry h.cursor
  obtain ⟨b,last⟩ := size_run (addr := (arena l).base) (word := 10240) entry cur
    (by rw [BitVec.add_zero]; exact congrArg (· + 13536) (h.ctx.work.trans work)) rfl grant sep
  exact ⟨a.append b,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,
    ⟨⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩,congrArg (· + 13536) h.ctx.work⟩,
    initialize_store (s := reserveState initial.pc s) (pc := sitePC initial.pc (entrySite .decode)) v⟩

theorem Positioned.consume {j : Nat} (h : Positioned initial l q (resumeSite .put) s)
    (v : l.Valid d) (bound : j < 32) (slot : q.slot = (challengeSlot l j).base)
    (entry : SaveEntry initial)
    (grant : s.mem.canWrite (marker l j).base 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((marker l j).base + BitVec.ofNat 64 z)) :
    let t := putWord s (sitePC initial.pc 91) (marker l j).base 0
    Replay initial.pc (continuation initial) s (consumeTrace initial.pc (marker l j).base) t ∧
    Positioned initial l q 91 t ∧ Consumed l j s.mem t.mem := by
  obtain ⟨path,last⟩ := consume_run (addr := (marker l j).base) (word := 0) entry h.cursor
    (congrArg (· + 64) (h.ctx.slot.trans slot)) rfl grant sep
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,consume_store v bound⟩

end Discv5.OnHandshake.ARM64
