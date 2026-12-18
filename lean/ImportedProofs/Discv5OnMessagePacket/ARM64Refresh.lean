import ImportedProofs.Discv5OnMessagePacket.ARM64Launch

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

def updateEvents (base work slot : Address) :=
  loadNowTrace base (work+24) ++ (tickTrace base ++ refreshTrace base (slot+64))

def updateStamp (base slot now : Address) (s : State) :=
  let loaded := loadNowState base now s
  let advanced := tickState base loaded
  refreshState base (slot+64) (now+1) advanced

theorem update_stamp {initial s : State} {work slot now : Address}
    (entry : SaveEntry initial)
    (pc : Cursor initial 23 s)
    (ctx : Context work s) (stored : s.readReg64 (.gpr 21) = slot)
    (data : s.mem.read64 (work+24) = now)
    (read : s.mem.canRead (work+24) 8 = true)
    (write : s.mem.canWrite (slot+64) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (slot+64 + BitVec.ofNat 64 z)) :
    let t := updateStamp initial.pc slot now s
    Replay initial.pc (continuation initial) s (updateEvents initial.pc work slot) t ∧
    Cursor initial (entrySite .dispatch) t ∧ Context work t ∧
    t.mem = s.mem.write64 (slot+64) (now+1) ∧ t.sp = s.sp := by
  obtain ⟨a,u⟩ := loadNow_run entry pc (congrArg (· + 24) ctx.workReg) data read
  obtain ⟨b,v⟩ := tick_run entry u
  obtain ⟨c,w⟩ := refresh_run entry v (addr := slot+64) (congrArg (· + 64) stored) (word := now+1) rfl write sep
  exact ⟨a.append (b.append c),w,⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,rfl,rfl⟩

end Discv5.OnMessagePacket.ARM64
