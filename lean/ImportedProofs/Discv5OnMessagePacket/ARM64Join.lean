import ImportedProofs.Discv5OnMessagePacket.ARM64Start

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

theorem after_dispatch {initial s : State} (entry : SaveEntry initial)
    (pc : Cursor initial (resumeSite .dispatch) s) :
    let t := s.setPC (sitePC initial.pc 48)
    Replay initial.pc (continuation initial) s [mark initial.pc 28] t ∧
    Cursor initial 48 t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = s.readReg64 .x0 := by
  obtain ⟨go,last⟩ := Cursor.jumpAt (i := 28) (j := 48) entry pc 80 rfl rfl
  exact ⟨go,last,rfl,rfl,rfl⟩

end Discv5.OnMessagePacket.ARM64
