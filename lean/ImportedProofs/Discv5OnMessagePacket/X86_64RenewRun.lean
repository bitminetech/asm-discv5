import ImportedProofs.Discv5OnMessagePacket.X86_64Refresh
import ImportedProofs.Discv5OnMessagePacket.Renew
import ImportedProofs.Discv5SendMessage.X86_64Writes

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open Crypto.X86_64 (byteView byteView_read64)

theorem refresh_packet {initial s : Cpu} {l : Layout} {d : SendMessage.Input}
    {i : Input} {j : Nat} (v : l.Valid d) (hit : session i = some j)
    (time : d.now = i.now) (before : Reply.Before (byteView s.mem) l d)
    (entry : SaveEntry initial)
    (pc : Cursor initial 23 s)
    (ctx : Context l.scratch.base s) (stored : s.regs.r12 = (l.slot j).base)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((l.slot j).base+64 + BitVec.ofNat 64 z)) :
    let t := updateStamp initial.rip (l.slot j).base i.now s
    Replay initial.rip (continuation initial) s (updateEvents initial.rip l.scratch.base (l.slot j).base) t ∧
    Cursor initial (entrySite .dispatch) t ∧ Context l.scratch.base t ∧
    Stamped l d j (byteView s.mem) (byteView t.mem) ∧ t.regs.rsp = s.regs.rsp := by
  have clock := before.now.trans time
  rw [← byteView_read64] at clock
  obtain ⟨path,next,context,write,ptr⟩ :=
    update_stamp entry pc ctx stored clock sep
  refine ⟨path,next,context,stamped v (session_bound hit) ?_,ptr⟩
  rw [time]
  rw [write]
  exact SendMessage.X86_64.word_effect s.mem _ _

end Discv5.OnMessagePacket.X86_64
