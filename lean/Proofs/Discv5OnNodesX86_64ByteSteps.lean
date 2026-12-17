import Proofs.Discv5OnNodesX86_64Segments
namespace Discv5.OnNodes.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def whichTrace (base addr : Address) : List Access := [readEvent base 40 addr 1]

def whichState (base : Address) (val : BitVec 8) (s : Cpu) :=
  movePC s .rax (val.zeroExtend 64) (sitePC base 41)

theorem which_run {initial s : Cpu} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 40 s) (location : s.regs.rbx + 127#64 = addr)
    (value : s.mem.read addr = val) :
    Replay initial.rip (continuation initial) s (whichTrace initial.rip addr) (whichState initial.rip val s) ∧
      Cursor initial 41 (whichState initial.rip val s) := by
  have h : s.regs.get .rbx + (127 : Address) = addr := location
  have path := cur.load8 (j := 41) entry .rax .rbx 127 4 rfl rfl
  dsimp only at path
  rw [h,value] at path
  exact path

def oldTotalTrace (base addr : Address) : List Access := [readEvent base 66 addr 1]

def oldTotalState (base : Address) (val : BitVec 8) (s : Cpu) :=
  movePC s .rax (val.zeroExtend 64) (sitePC base 67)

theorem oldTotal_run {initial s : Cpu} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 66 s) (location : s.regs.rbx + 138#64 = addr)
    (value : s.mem.read addr = val) :
    Replay initial.rip (continuation initial) s (oldTotalTrace initial.rip addr) (oldTotalState initial.rip val s) ∧
      Cursor initial 67 (oldTotalState initial.rip val s) := by
  have h : s.regs.get .rbx + (138 : Address) = addr := location
  have path := cur.load8 (j := 67) entry .rax .rbx 138 7 rfl rfl
  dsimp only at path
  rw [h,value] at path
  exact path

def setTotalTrace (base addr : Address) : List Access := [⟨sitePC base 76,6,none,some (addr,1)⟩]

def setTotalState (base addr : Address) (val : Address) (s : Cpu) :=
  putOctet s (sitePC base 77) addr val

theorem setTotal_run {initial s : Cpu} {addr : Address} {val : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 76 s) (location : s.regs.rbx + 138#64 = addr)
    (value : s.regs.rax = val)
    (sep : ∀ z < 1, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (setTotalTrace initial.rip addr) (setTotalState initial.rip addr val s) ∧
      Cursor initial 77 (setTotalState initial.rip addr val s) := by
  exact cur.store8 (j := 77) entry .rbx 138 addr val 6 location
    (Or.inr ⟨.rax,rfl,value⟩) rfl sep

def seenTrace (base addr : Address) : List Access := [readEvent base 77 addr 1]

def seenState (base : Address) (val : BitVec 8) (s : Cpu) :=
  movePC s .rcx (val.zeroExtend 64) (sitePC base 78)

theorem seen_run {initial s : Cpu} {addr : Address} {val : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 77 s) (location : s.regs.rbx + 137#64 = addr)
    (value : s.mem.read addr = val) :
    Replay initial.rip (continuation initial) s (seenTrace initial.rip addr) (seenState initial.rip val s) ∧
      Cursor initial 78 (seenState initial.rip val s) := by
  have h : s.regs.get .rbx + (137 : Address) = addr := location
  have path := cur.load8 (j := 78) entry .rcx .rbx 137 7 rfl rfl
  dsimp only at path
  rw [h,value] at path
  exact path

def setSeenTrace (base addr : Address) : List Access := [⟨sitePC base 79,6,none,some (addr,1)⟩]

def setSeenState (base addr : Address) (val : Address) (s : Cpu) :=
  putOctet s (sitePC base 80) addr val

theorem setSeen_run {initial s : Cpu} {addr : Address} {val : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 79 s) (location : s.regs.rbx + 137#64 = addr)
    (value : s.regs.rcx = val)
    (sep : ∀ z < 1, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (setSeenTrace initial.rip addr) (setSeenState initial.rip addr val s) ∧
      Cursor initial 80 (setSeenState initial.rip addr val s) := by
  exact cur.store8 (j := 80) entry .rbx 137 addr val 6 location
    (Or.inr ⟨.rcx,rfl,value⟩) rfl sep

end Discv5.OnNodes.X86_64
