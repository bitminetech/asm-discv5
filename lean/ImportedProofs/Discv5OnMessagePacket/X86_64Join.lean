import ImportedProofs.Discv5OnMessagePacket.X86_64Start

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

theorem after_dispatch {initial s : Cpu} (entry : SaveEntry initial)
    (pc : Cursor initial (resumeSite .dispatch) s)
    (valid : canonical (sitePC initial.rip 49) = true) :
    let t := s.setRip (sitePC initial.rip 49)
    Replay initial.rip (continuation initial) s [event initial.rip 28] t ∧
    Cursor initial 49 t ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rax = s.regs.rax := by
  obtain ⟨go,last⟩ := Cursor.jumpAt (i := 28) (j := 49) entry pc 2 68 rfl rfl valid
  exact ⟨go,last,rfl,rfl,rfl⟩

end Discv5.OnMessagePacket.X86_64
