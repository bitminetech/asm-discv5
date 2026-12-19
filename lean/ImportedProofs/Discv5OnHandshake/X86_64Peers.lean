import ImportedProofs.Discv5OnHandshake.X86_64Resume
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

variable {l : Layout} {d : SendMessage.Input} {q : Pointers} {v : Word} {initial s : Cpu}

theorem Positioned.keepSlot (h : Positioned initial l q 16 s)
    (entry : SaveEntry initial) (arg : s.regs.rax = v) :
    let t := keepSlotState initial.rip s
    Replay initial.rip (continuation initial) s (keepSlotTrace initial.rip) t ∧
    Positioned initial l {q with slot := v, flag := 0} 18 t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := keepSlot_run entry h.cursor
  refine ⟨path,⟨last,h.sp,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl⟩
  · exact h.ctx.work
  · exact h.ctx.state
  · exact arg
  · exact h.ctx.key
  · rfl
  · exact h.ctx.sender

theorem Positioned.fromCache (h : Positioned initial l q 41 s)
    (entry : SaveEntry initial) (arg : s.regs.rax = v) :
    let t := fromCacheState initial.rip s
    Replay initial.rip (continuation initial) s (fromCacheTrace initial.rip) t ∧
    Positioned initial l {q with key := v + 32} (entrySite .verify) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := fromCache_run entry h.cursor
  refine ⟨path,⟨last,h.sp,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl⟩
  · exact h.ctx.work
  · exact h.ctx.state
  · exact h.ctx.slot
  · exact congrArg (· + 32) arg
  · exact h.ctx.flag
  · exact h.ctx.sender

theorem Positioned.fromRecord (h : Positioned initial l q 33 s)
    (entry : SaveEntry initial)
    (valid : canonical (sitePC initial.rip 42) = true) :
    let t := (fromRecordState initial.rip s).setRip (sitePC initial.rip 42)
    Replay initial.rip (continuation initial) s (fromRecordTrace initial.rip ++ [event initial.rip 35]) t ∧
    Positioned initial l {q with key := q.work + 2296, flag := 1} (entrySite .verify) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := fromRecord_run entry h.cursor
  obtain ⟨jump,finish⟩ := join_run entry last valid
  refine ⟨path.append jump,⟨finish,h.sp,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl⟩
  · exact h.ctx.work
  · exact h.ctx.state
  · exact h.ctx.slot
  · exact congrArg (· + 2296) h.ctx.work
  · rfl
  · exact h.ctx.sender

end Discv5.OnHandshake.X86_64
