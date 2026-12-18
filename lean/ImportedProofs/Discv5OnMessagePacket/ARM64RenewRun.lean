import ImportedProofs.Discv5OnMessagePacket.ARM64Refresh
import ImportedProofs.Discv5OnMessagePacket.Renew
import ImportedProofs.Discv5SendMessage.ARM64Writes

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)

theorem refresh_packet {initial s : State} {l : Layout} {d : SendMessage.Input}
    {i : Input} {j : Nat} (v : l.Valid d) (hit : session i = some j)
    (time : d.now = i.now) (before : Reply.Before s.mem l d)
    (entry : SaveEntry initial)
    (pc : Cursor initial 23 s)
    (ctx : Context l.scratch.base s) (stored : s.readReg64 (.gpr 21) = (l.slot j).base)
    (read : s.mem.canRead (l.scratch.base+24) 8 = true)
    (write : s.mem.canWrite ((l.slot j).base+64) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((l.slot j).base+64 + BitVec.ofNat 64 z)) :
    let t := updateStamp initial.pc (l.slot j).base i.now s
    Replay initial.pc (continuation initial) s (updateEvents initial.pc l.scratch.base (l.slot j).base) t ∧
    Cursor initial (entrySite .dispatch) t ∧ Context l.scratch.base t ∧
    Stamped l d j s.mem t.mem ∧ t.sp = s.sp := by
  have clock := before.now.trans time
  obtain ⟨path,next,context,write,ptr⟩ :=
    update_stamp entry pc ctx stored clock read write sep
  refine ⟨path,next,context,stamped v (session_bound hit) ?_,ptr⟩
  rw [time]
  rw [write]
  exact SendMessage.ARM64.word_effect s.mem _ _

end Discv5.OnMessagePacket.ARM64
