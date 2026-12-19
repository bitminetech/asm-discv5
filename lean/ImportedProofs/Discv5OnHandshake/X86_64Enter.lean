import ImportedProofs.Discv5OnHandshake.X86_64Start
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open Crypto.X86_64 (byteView byteView_read64)

def entryTrace (l : Layout) (s : Cpu) :=
  beginTrace s ++ (workTrace s.rip ++ readStateTrace s.rip (l.scratch.base+8))

def entryState (l : Layout) (s : Cpu) :=
  readStateState s.rip l.state (workState s.rip (frameState s))

theorem enter_handshake {s : Cpu} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .x86_64) (origin : s.regs.rsp = l.sp)
    (entry : SaveEntry s)
    (arg : s.regs.rdi = l.scratch.base)
    (data : ChallengeView l i (byteView s.mem)) :
    let t := entryState l s
    Replay s.rip (continuation s) s (entryTrace l s) t ∧
    Cursor s (entrySite .probe) t ∧ t.regs.rsp = resumeSP l ∧
    Intact l (byteView s.mem) (byteView t.mem) ∧
    ∃ q, q.work = l.scratch.base ∧ q.state = l.state ∧ Before q t .probe := by
  obtain ⟨path,pc,sp,work,same⟩ := begin_handshake v arch origin entry arg
  obtain ⟨a,cur⟩ := work_run entry pc
  have word := ((same.scratch v).word 8 (by have := v.room; omega)).trans data.state
  rw [← byteView_read64] at word
  obtain ⟨b,last⟩ := readState_run (word := l.state) (addr := l.scratch.base+8)
    entry cur (congrArg (· + 8) work) word
  let t := entryState l s
  refine ⟨path.append (a.append b),last,sp,same,
    ⟨l.scratch.base,l.state,t.regs.rbx,t.regs.rbp,t.regs.r14⟩,
    rfl,rfl,⟨work,rfl,rfl,rfl,rfl⟩,work⟩

end Discv5.OnHandshake.X86_64
