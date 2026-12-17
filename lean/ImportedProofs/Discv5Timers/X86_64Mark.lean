import ImportedProofs.Discv5Timers.X86_64Reschedule

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

theorem allocated_run {initial s : Cpu} {answer : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 55 s)
    (valid : canonical (sitePC initial.rip 60) = true)
    (status : s.regs.rax = answer) :
    let t := request_startResultState initial.rip answer s
    Replay initial.rip (continuation initial) s (request_startResultTrace initial.rip) t ∧
    Cursor initial (if answer = 0 then 60 else 57) t ∧ Held s t := by
  obtain ⟨r,h⟩ := request_startResult_run entry cur status valid
  rw [← allocation_case]
  exact ⟨r,h,by constructor <;> rfl⟩

def markFlag (base node : Word) (s : Cpu) :=
  setPendingState base (node+108) 1 s

def markTrace (base node : Word) :=
  setPendingTrace base (node+108) ++
    (addDelayTrace base ++ retryTrace base (node+128))

def markState (base node now : Word) (s : Cpu) :=
  retryState base (node+128) (now+30000)
    (addDelayState base (markFlag base node s))

theorem mark_run {initial s : Cpu} {node now : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 57 s)
    (ptr : s.regs.r14 = node) (clock : s.regs.r13 = now)
    (sep : ∀ z < 1, ¬ (callerCode initial).Contains (node+108 + BitVec.ofNat 64 z))
    (apart : ∀ z < 8, ¬ (callerCode initial).Contains (node+128 + BitVec.ofNat 64 z)) :
    let t := markState initial.rip node now s
    Replay initial.rip (continuation initial) s (markTrace initial.rip node) t ∧
    Cursor initial 60 t ∧
    t.mem = (s.mem.writeSize .b (node+108) 1).writeSize .q (node+128) (now+30000) ∧
    t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r15 = s.regs.r15 := by
  obtain ⟨r1,d⟩ := setPending_run (val := 1) entry cur (congrArg (· + 108#64) ptr) rfl sep
  obtain ⟨r2,e⟩ := addDelay_run entry d
  obtain ⟨r3,f⟩ := retry_run entry e (congrArg (· + 128#64) ptr) (congrArg (· + 30000#64) clock) apart
  exact ⟨r1.append (r2.append r3),f,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.Timers.X86_64
