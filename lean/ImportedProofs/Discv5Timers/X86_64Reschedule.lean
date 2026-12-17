import ImportedProofs.Discv5Timers.X86_64Alarm

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def pingDeadlineTrace (base state : Word) :=
  plusSecondTrace base ++ saveCheckTrace base (state+160)

def pingDeadlineState (base state now : Word) (s : Cpu) :=
  saveCheckState base (state+160) (now+1000) (plusSecondState base s)

theorem pingDeadline_run {initial s : Cpu} {state now : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 27 s)
    (ptr : s.regs.rbx = state) (clock : s.regs.r13 = now)
    (apart : ∀ z < 8, ¬(callerCode initial).Contains (state+160 + BitVec.ofNat 64 z)) :
    let t := pingDeadlineState initial.rip state now s
    Replay initial.rip (continuation initial) s (pingDeadlineTrace initial.rip state) t ∧
    Cursor initial 29 t ∧
    t.mem = s.mem.writeSize .q (state+160) (now+1000) ∧
    t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r15 = s.regs.r15 := by
  obtain ⟨r,c⟩ := plusSecond_run entry cur
  have value : (plusSecondState initial.rip s).regs.rax = now + 1000 := by
    exact congrArg (· + 1000#64) clock
  obtain ⟨w,d⟩ := saveCheck_run entry c (congrArg (· + 160#64) ptr) value apart
  exact ⟨r.append w,d,rfl,rfl,rfl,rfl,rfl⟩

def refreshDeadlineTrace (base state : Word) :=
  nextRefreshTrace base ++ writeRefreshTrace base (state+168)

def refreshDeadlineState (base state now : Word) (s : Cpu) :=
  writeRefreshState base (state+168) (now+1800000) (nextRefreshState base s)

theorem refreshDeadline_run {initial s : Cpu} {state now : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 65 s)
    (ptr : s.regs.rbx = state) (clock : s.regs.r13 = now)
    (apart : ∀ z < 8, ¬(callerCode initial).Contains (state+168 + BitVec.ofNat 64 z)) :
    let t := refreshDeadlineState initial.rip state now s
    Replay initial.rip (continuation initial) s (refreshDeadlineTrace initial.rip state) t ∧
    Cursor initial 68 t ∧
    t.mem = s.mem.writeSize .q (state+168) (now+1800000) ∧
    t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r15 = s.regs.r15 := by
  obtain ⟨r,c⟩ := nextRefresh_run entry cur
  have value : (nextRefreshState initial.rip s).regs.rax = now + 1800000 := by
    change 1800000#64 + s.regs.r13 = _
    rw [clock,BitVec.add_comm]
    rfl
  obtain ⟨w,d⟩ := writeRefresh_run entry c (congrArg (· + 168#64) ptr) value apart
  exact ⟨r.append w,d,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.Timers.X86_64
