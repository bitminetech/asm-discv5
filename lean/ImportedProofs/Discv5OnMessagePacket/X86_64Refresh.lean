import ImportedProofs.Discv5OnMessagePacket.X86_64Launch

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

def updateEvents (base work slot : Address) :=
  loadNowTrace base (work+24) ++ (tickTrace base ++ refreshTrace base (slot+64))

def updateStamp (base slot now : Address) (s : Cpu) :=
  let loaded := loadNowState base now s
  let advanced := tickState base loaded
  refreshState base (slot+64) advanced

theorem update_stamp {initial s : Cpu} {work slot now : Address}
    (entry : SaveEntry initial)
    (pc : Cursor initial 23 s)
    (ctx : Context work s) (stored : s.regs.r12 = slot)
    (data : s.mem.readSize .q (work+24) = now)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (slot+64 + BitVec.ofNat 64 z)) :
    let t := updateStamp initial.rip slot now s
    Replay initial.rip (continuation initial) s (updateEvents initial.rip work slot) t ∧
    Cursor initial (entrySite .dispatch) t ∧ Context work t ∧
    t.mem = s.mem.writeSize .q (slot+64) (now+1) ∧ t.regs.rsp = s.regs.rsp := by
  obtain ⟨a,u⟩ := loadNow_run entry pc (congrArg (· + 24) ctx.workReg) data
  obtain ⟨b,v⟩ := tick_run entry u
  obtain ⟨c,w⟩ := refresh_run entry v (addr := slot+64) (congrArg (· + 64) stored) sep
  exact ⟨a.append (b.append c),w,⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,rfl,rfl⟩

end Discv5.OnMessagePacket.X86_64
