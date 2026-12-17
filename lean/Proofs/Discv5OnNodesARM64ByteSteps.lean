import Proofs.Discv5OnNodesARM64Segments
namespace Discv5.OnNodes.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def purposeTrace (base addr : Address) : List Access := [⟨sitePC base 37,some (addr,1),none⟩]

def purposeState (base : Address) (val : BitVec 8) (s : State) :=
  update s 9 (val.zeroExtend 64) (sitePC base 38)

theorem purpose_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 37 s) (location : s.readReg64 (.gpr 19) + 126#64 = addr)
    (value : s.mem.read8 addr = val)
    (grant : s.mem.canRead addr 1 = true) :
    Replay initial.pc (continuation initial) s (purposeTrace initial.pc addr) (purposeState initial.pc val s) ∧
      Cursor initial 38 (purposeState initial.pc val s) := by
  exact cur.load8 (j := 38) entry 9 19 126 addr val (by decide) location value rfl rfl grant

def whichTrace (base addr : Address) : List Access := [⟨sitePC base 40,some (addr,1),none⟩]

def whichState (base : Address) (val : BitVec 8) (s : State) :=
  update s 9 (val.zeroExtend 64) (sitePC base 41)

theorem which_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 40 s) (location : s.readReg64 (.gpr 19) + 127#64 = addr)
    (value : s.mem.read8 addr = val)
    (grant : s.mem.canRead addr 1 = true) :
    Replay initial.pc (continuation initial) s (whichTrace initial.pc addr) (whichState initial.pc val s) ∧
      Cursor initial 41 (whichState initial.pc val s) := by
  exact cur.load8 (j := 41) entry 9 19 127 addr val (by decide) location value rfl rfl grant

def oldTotalTrace (base addr : Address) : List Access := [⟨sitePC base 89,some (addr,1),none⟩]

def oldTotalState (base : Address) (val : BitVec 8) (s : State) :=
  update s 9 (val.zeroExtend 64) (sitePC base 90)

theorem oldTotal_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 89 s) (location : s.readReg64 (.gpr 19) + 138#64 = addr)
    (value : s.mem.read8 addr = val)
    (grant : s.mem.canRead addr 1 = true) :
    Replay initial.pc (continuation initial) s (oldTotalTrace initial.pc addr) (oldTotalState initial.pc val s) ∧
      Cursor initial 90 (oldTotalState initial.pc val s) := by
  exact cur.load8 (j := 90) entry 9 19 138 addr val (by decide) location value rfl rfl grant

def setTotalTrace (base addr : Address) : List Access := [⟨sitePC base 97,none,some (addr,1)⟩]

def setTotalState (base addr : Address) (val : BitVec 8) (s : State) :=
  putOctet s (sitePC base 98) addr val

theorem setTotal_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 97 s) (location : s.readReg64 (.gpr 19) + 138#64 = addr)
    (value : (s.readReg64 (.gpr 9)).truncate 8 = val)
    (grant : s.mem.canWrite addr 1 = true)
    (sep : ¬(callerCode initial).Contains addr) :
    Replay initial.pc (continuation initial) s (setTotalTrace initial.pc addr) (setTotalState initial.pc addr val s) ∧
      Cursor initial 98 (setTotalState initial.pc addr val s) := by
  exact cur.store8 (j := 98) entry (.gpr 9) 19 138 addr val location value rfl rfl grant sep

def seenTrace (base addr : Address) : List Access := [⟨sitePC base 98,some (addr,1),none⟩]

def seenState (base : Address) (val : BitVec 8) (s : State) :=
  update s 10 (val.zeroExtend 64) (sitePC base 99)

theorem seen_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 98 s) (location : s.readReg64 (.gpr 19) + 137#64 = addr)
    (value : s.mem.read8 addr = val)
    (grant : s.mem.canRead addr 1 = true) :
    Replay initial.pc (continuation initial) s (seenTrace initial.pc addr) (seenState initial.pc val s) ∧
      Cursor initial 99 (seenState initial.pc val s) := by
  exact cur.load8 (j := 99) entry 10 19 137 addr val (by decide) location value rfl rfl grant

def setSeenTrace (base addr : Address) : List Access := [⟨sitePC base 100,none,some (addr,1)⟩]

def setSeenState (base addr : Address) (val : BitVec 8) (s : State) :=
  putOctet s (sitePC base 101) addr val

theorem setSeen_run {initial s : State} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 100 s) (location : s.readReg64 (.gpr 19) + 137#64 = addr)
    (value : (s.readReg64 (.gpr 10)).truncate 8 = val)
    (grant : s.mem.canWrite addr 1 = true)
    (sep : ¬(callerCode initial).Contains addr) :
    Replay initial.pc (continuation initial) s (setSeenTrace initial.pc addr) (setSeenState initial.pc addr val s) ∧
      Cursor initial 101 (setSeenState initial.pc addr val s) := by
  exact cur.store8 (j := 101) entry (.gpr 10) 19 137 addr val location value rfl rfl grant sep

end Discv5.OnNodes.ARM64
