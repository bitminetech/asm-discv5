import Proofs.Discv5TimersX86_64Init
import ImportedProofs.Discv5Timers.X86_64Mark

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def beginTrace (base work : Word) : List Access :=
  setupEvents base ++ readStateTrace base (work+8) ++
    readClockTrace base (work+24) ++ requestsTrace base

def beginState (base state now : Word) (s : Cpu) :=
  requestsState base (readClockState base now
    (readStateState base state (setupCall base s)))

theorem begin_run {initial s : Cpu} {work state now : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (arg : s.regs.rdi = work)
    (read8 : s.mem.readSize .q (work+8) = state)
    (read24 : s.mem.readSize .q (work+24) = now) :
    let t := beginState initial.rip state now s
    Replay initial.rip (continuation initial) s (beginTrace initial.rip work) t ∧
    Cursor initial 12 t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rbp = state + 233136 ∧ t.regs.r12 = 32 ∧
    t.regs.rbx = state ∧ t.regs.r13 = now ∧ t.regs.r15 = work := by
  have r0 := setup_call entry cur
  have c : Cursor initial 8 (setupCall initial.rip s) := ⟨rfl,cur.live,cur.image⟩
  obtain ⟨r1,d⟩ := readState_run entry c (congrArg (· + 8#64) arg) read8
  obtain ⟨r2,e⟩ := readClock_run entry d (congrArg (· + 24#64) arg) read24
  obtain ⟨r3,f⟩ := requests_run entry e
  refine ⟨((r0.append r1).append r2).append r3,f,?_⟩
  simp only [beginState,setupCall,readStateState,readClockState,requestsState,movePC,Regs.set,arg,and_self]

theorem seed_run {initial s : Cpu} {state : Word} {i : Input}
    (entry : SaveEntry initial) (cur : Cursor initial 29 s)
    (ptr : s.regs.rbx = state) (clock : s.regs.r13 = i.now) :
    let t := candidatesState initial.rip s
    Replay initial.rip (continuation initial) s (candidatesTrace initial.rip) t ∧
    Track initial t t (state+2096) i 0 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r15 = s.regs.r15 := by
  obtain ⟨run,h⟩ := candidates_run entry cur
  refine ⟨run,⟨h,rfl,rfl,rfl,rfl,?_,rfl,rfl,clock⟩,rfl,rfl,rfl,rfl,rfl⟩
  change s.regs.rbx + 2096#64 = (state+2096) + 0#64
  rw [ptr,BitVec.add_zero]
  rfl

theorem lookup_seed_run {initial s : Cpu} {state : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 71 s)
    (ptr : s.regs.rbx = state) :
    let t := lookupsState initial.rip s
    Replay initial.rip (continuation initial) s (lookupsTrace initial.rip) t ∧
    Cursor initial 73 t ∧
    t.regs.rbp = state + 238000 ∧ t.regs.r12 = 4 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r15 = s.regs.r15 := by
  obtain ⟨run,h⟩ := lookups_run entry cur
  refine ⟨run,h,?_⟩
  simp only [lookupsState,movePC,Regs.set,ptr,and_self]

end Discv5.Timers.X86_64
