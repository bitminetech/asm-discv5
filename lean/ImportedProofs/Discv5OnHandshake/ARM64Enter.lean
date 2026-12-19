import ImportedProofs.Discv5OnHandshake.ARM64Start
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open Discv5.Bucket.ARM64 (pushed)

def entryTrace (l : Layout) (s : State) :=
  beginTrace s ++ (workTrace s.pc ++ readStateTrace s.pc (l.scratch.base+8))

def entryState (l : Layout) (s : State) :=
  readStateState s.pc l.state (workState s.pc (pushed s 6))

theorem enter_handshake {s : State} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .arm64) (origin : s.sp = l.sp)
    (entry : SaveEntry s)
    (arg : s.readReg64 .x0 = l.scratch.base)
    (data : ChallengeView l i s.mem)
    (read : (pushed s 6).mem.canRead (l.scratch.base+8) 8 = true) :
    let t := entryState l s
    Replay s.pc (continuation s) s (entryTrace l s) t ∧
    Cursor s (entrySite .probe) t ∧ t.sp = resumeSP l ∧
    Intact l s.mem t.mem ∧
    ∃ q, q.work = l.scratch.base ∧ q.state = l.state ∧ Before q t .probe := by
  obtain ⟨path,pc,sp,work,same⟩ := begin_handshake v arch origin entry arg
  obtain ⟨a,cur⟩ := work_run entry pc
  have word := ((same.scratch v).word 8 (by have := v.room; omega)).trans data.state
  obtain ⟨b,last⟩ := readState_run (word := l.state) (addr := l.scratch.base+8)
    entry cur (congrArg (· + 8) work) word read
  let t := entryState l s
  refine ⟨path.append (a.append b),last,sp,same,
    ⟨l.scratch.base,l.state,t.readReg64 (.gpr 19),t.readReg64 (.gpr 20),t.readReg64 (.gpr 23)⟩,
    rfl,rfl,⟨work,rfl,rfl,rfl,rfl⟩,work⟩

end Discv5.OnHandshake.ARM64
