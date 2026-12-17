import Proofs.Discv5TimersARM64Segments
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def liveSlotTrace (base addr : Address) : List Access := [⟨sitePC base 16,some (addr,1),none⟩]

def liveSlotState (base : Address) (val : BitVec 8) (s : State) :=
  update s 9 (val.zeroExtend 64) (sitePC base 17)

theorem liveSlot_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 16 s) (location : s.readReg64 (.gpr 20) + 124#64 = addr)
    (value : s.mem.read8 addr = val)
    (grant : s.mem.canRead addr 1 = true) :
    Replay initial.pc (continuation initial) s (liveSlotTrace initial.pc addr) (liveSlotState initial.pc val s) ∧
      Cursor initial 17 (liveSlotState initial.pc val s) := by
  exact cur.load8 (j := 17) entry 9 20 124 addr val (by decide) location value rfl rfl grant

def seenTrace (base addr : Address) : List Access := [⟨sitePC base 21,some (addr,1),none⟩]

def seenState (base : Address) (val : BitVec 8) (s : State) :=
  update s 9 (val.zeroExtend 64) (sitePC base 22)

theorem seen_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s) (location : s.readReg64 (.gpr 20) + 137#64 = addr)
    (value : s.mem.read8 addr = val)
    (grant : s.mem.canRead addr 1 = true) :
    Replay initial.pc (continuation initial) s (seenTrace initial.pc addr) (seenState initial.pc val s) ∧
      Cursor initial 22 (seenState initial.pc val s) := by
  exact cur.load8 (j := 22) entry 9 20 137 addr val (by decide) location value rfl rfl grant

def presenceTrace (base addr : Address) : List Access := [⟨sitePC base 38,some (addr,1),none⟩]

def presenceState (base : Address) (val : BitVec 8) (s : State) :=
  update s 9 (val.zeroExtend 64) (sitePC base 39)

theorem presence_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) (location : s.readReg64 (.gpr 20) + 104#64 = addr)
    (value : s.mem.read8 addr = val)
    (grant : s.mem.canRead addr 1 = true) :
    Replay initial.pc (continuation initial) s (presenceTrace initial.pc addr) (presenceState initial.pc val s) ∧
      Cursor initial 39 (presenceState initial.pc val s) := by
  exact cur.load8 (j := 39) entry 9 20 104 addr val (by decide) location value rfl rfl grant

def pendingTrace (base addr : Address) : List Access := [⟨sitePC base 41,some (addr,1),none⟩]

def pendingState (base : Address) (val : BitVec 8) (s : State) :=
  update s 9 (val.zeroExtend 64) (sitePC base 42)

theorem pending_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) (location : s.readReg64 (.gpr 20) + 108#64 = addr)
    (value : s.mem.read8 addr = val)
    (grant : s.mem.canRead addr 1 = true) :
    Replay initial.pc (continuation initial) s (pendingTrace initial.pc addr) (pendingState initial.pc val s) ∧
      Cursor initial 42 (pendingState initial.pc val s) := by
  exact cur.load8 (j := 42) entry 9 20 108 addr val (by decide) location value rfl rfl grant

def setPendingTrace (base addr : Address) : List Access := [⟨sitePC base 63,none,some (addr,1)⟩]

def setPendingState (base addr : Address) (val : BitVec 8) (s : State) :=
  putOctet s (sitePC base 64) addr val

theorem setPending_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 63 s) (location : s.readReg64 (.gpr 23) + 108#64 = addr)
    (value : (s.readReg64 (.gpr 9)).truncate 8 = val)
    (grant : s.mem.canWrite addr 1 = true)
    (sep : ¬(callerCode initial).Contains addr) :
    Replay initial.pc (continuation initial) s (setPendingTrace initial.pc addr) (setPendingState initial.pc addr val s) ∧
      Cursor initial 64 (setPendingState initial.pc addr val s) := by
  exact cur.store8 (j := 64) entry (.gpr 9) 23 108 addr val location value rfl rfl grant sep

end Discv5.Timers.ARM64
