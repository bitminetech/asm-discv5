import ImportedProofs.Discv5OnHandshake.ARM64Resume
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

theorem Positioned.keepSlot (h : Positioned initial l q 15 s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 0) = v) :
    let t := keepSlotState initial.pc s
    Replay initial.pc (continuation initial) s (keepSlotTrace initial.pc) t ∧
    Positioned initial l {q with slot := v, flag := 0} 17 t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := keepSlot_run entry h.cursor
  refine ⟨path,⟨last,h.sp,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl⟩
  · exact h.ctx.work
  · exact h.ctx.state
  · exact arg
  · exact h.ctx.key
  · rfl
  · exact h.ctx.sender

theorem Positioned.fromCache (h : Positioned initial l q 42 s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 0) = v) :
    let t := fromCacheState initial.pc s
    Replay initial.pc (continuation initial) s (fromCacheTrace initial.pc) t ∧
    Positioned initial l {q with key := v + 32} (entrySite .verify) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := fromCache_run entry h.cursor
  refine ⟨path,⟨last,h.sp,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl⟩
  · exact h.ctx.work
  · exact h.ctx.state
  · exact h.ctx.slot
  · exact congrArg (· + 32) arg
  · exact h.ctx.flag
  · exact h.ctx.sender

theorem Positioned.fromRecord (h : Positioned initial l q 34 s)
    (entry : SaveEntry initial) :
    let t := (fromRecordState initial.pc s).setPC (sitePC initial.pc 43)
    Replay initial.pc (continuation initial) s (fromRecordTrace initial.pc ++ [mark initial.pc 37]) t ∧
    Positioned initial l {q with key := q.work + 2296, flag := 1} (entrySite .verify) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := fromRecord_run entry h.cursor
  obtain ⟨jump,finish⟩ := join_run entry last
  refine ⟨path.append jump,⟨finish,h.sp,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl⟩
  · exact h.ctx.work
  · exact h.ctx.state
  · exact h.ctx.slot
  · exact congrArg (· + 2296) h.ctx.work
  · rfl
  · exact h.ctx.sender

end Discv5.OnHandshake.ARM64
