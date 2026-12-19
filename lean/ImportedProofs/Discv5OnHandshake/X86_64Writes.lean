import ImportedProofs.Discv5OnHandshake.X86_64Reads
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

variable {l : Layout} {d : SendMessage.Input} {q : Pointers} {v : Word} {initial s : Cpu}

open OnMessagePacket (challengeSlot marker challenge_slot)
open Crypto.X86_64 (byteView)

theorem Positioned.reserve (h : Positioned initial l q 20 s)
    (v : l.Valid d) (work : q.work = l.scratch.base) (entry : SaveEntry initial)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((arena l).base + BitVec.ofNat 64 z)) :
    let t := putWord (reserveState initial.rip s) (sitePC initial.rip (entrySite .decode)) (arena l).base 10240
    Replay initial.rip (continuation initial) s
      (reserveTrace initial.rip ++ [writeEvent initial.rip 21 (arena l).base]) t ∧
    Positioned initial l q (entrySite .decode) t ∧ Before q t .decode ∧
    Store l (byteView s.mem) (byteView t.mem) (arena l).base 10240 := by
  obtain ⟨a,cur⟩ := reserve_run entry h.cursor
  obtain ⟨b,last⟩ := size_run (addr := (arena l).base) entry cur
    (by rw [BitVec.add_zero]; exact congrArg (· + 13536) (h.ctx.work.trans work)) sep
  exact ⟨a.append b,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,
    ⟨⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩,congrArg (· + 13536) h.ctx.work⟩,
    initialize_store (s := reserveState initial.rip s) (pc := sitePC initial.rip (entrySite .decode)) v⟩

theorem Positioned.consume {j : Nat} (h : Positioned initial l q (resumeSite .put) s)
    (v : l.Valid d) (bound : j < 32) (slot : q.slot = (challengeSlot l j).base)
    (entry : SaveEntry initial)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((marker l j).base + BitVec.ofNat 64 z)) :
    let t := putWord s (sitePC initial.rip 82) (marker l j).base 0
    Replay initial.rip (continuation initial) s [writeEvent initial.rip 81 (marker l j).base] t ∧
    Positioned initial l q 82 t ∧ Consumed l j (byteView s.mem) (byteView t.mem) := by
  obtain ⟨path,last⟩ := consume_run (addr := (marker l j).base) entry h.cursor
    (congrArg (· + 64) (h.ctx.slot.trans slot)) sep
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,consume_store v bound⟩

end Discv5.OnHandshake.X86_64
