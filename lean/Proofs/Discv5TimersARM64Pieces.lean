import Proofs.Discv5TimersARM64FrameSteps
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readStateTrace (base addr : Address) : List Access := [⟨sitePC base 8,some (addr,8),none⟩]

def readStateState (base word : Address) (s : State) :=
  let t9 := update s 19 word (sitePC base 9)
  t9

theorem readState_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 8 s)
    (location : s.readReg64 (.gpr 28) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readStateTrace initial.pc addr) (readStateState initial.pc word s) ∧
      Cursor initial 9 (readStateState initial.pc word s) := by
  obtain ⟨r8,c9⟩ := cur.load (j := 9) entry 19 28 8 addr word  (by decide) location value rfl rfl grant
  exact ⟨r8,c9⟩

def readClockTrace (base addr : Address) : List Access := [⟨sitePC base 9,some (addr,8),none⟩]

def readClockState (base word : Address) (s : State) :=
  let t10 := update s 22 word (sitePC base 10)
  t10

theorem readClock_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 9 s)
    (location : s.readReg64 (.gpr 28) + 24#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readClockTrace initial.pc addr) (readClockState initial.pc word s) ∧
      Cursor initial 10 (readClockState initial.pc word s) := by
  obtain ⟨r9,c10⟩ := cur.load (j := 10) entry 22 28 24 addr word  (by decide) location value rfl rfl grant
  exact ⟨r9,c10⟩

end Discv5.Timers.ARM64
