import Proofs.Discv5TimersX86_64FrameSteps
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readStateTrace (base addr : Address) : List Access := [readEvent base 8 addr 8]

def readStateState (base word : Address) (s : Cpu) :=
  let t9 := movePC s .rbx word (sitePC base 9)
  t9

theorem readState_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 8 s)
    (location : s.regs.r15 + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (readStateTrace initial.rip addr) (readStateState initial.rip word s) ∧
      Cursor initial 9 (readStateState initial.rip word s) := by
  have found : s.regs.get .r15 + (8 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 9) entry .rbx .r15 8 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r8,c9⟩ := path
  exact ⟨r8,c9⟩

def readClockTrace (base addr : Address) : List Access := [readEvent base 9 addr 8]

def readClockState (base word : Address) (s : Cpu) :=
  let t10 := movePC s .r13 word (sitePC base 10)
  t10

theorem readClock_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 9 s)
    (location : s.regs.r15 + 24#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (readClockTrace initial.rip addr) (readClockState initial.rip word s) ∧
      Cursor initial 10 (readClockState initial.rip word s) := by
  have found : s.regs.get .r15 + (24 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 10) entry .r13 .r15 24 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r9,c10⟩ := path
  exact ⟨r9,c10⟩

end Discv5.Timers.X86_64
