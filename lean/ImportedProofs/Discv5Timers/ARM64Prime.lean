import Proofs.Discv5TimersARM64Init
import ImportedProofs.Discv5Timers.ARM64Mark

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def beginTrace (base work : Word) : List Access :=
  setupEvents base ++ readStateTrace base (work+8) ++
    readClockTrace base (work+24) ++ requestsTrace base

def beginState (base state now : Word) (s : State) :=
  requestsState base (readClockState base now
    (readStateState base state (setupCall base s)))

theorem begin_run {initial s : State} {work state now : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (arg : s.readReg64 (.gpr 0) = work)
    (read8 : s.mem.read64 (work+8) = state) (g8 : s.mem.canRead (work+8) 8 = true)
    (read24 : s.mem.read64 (work+24) = now) (g24 : s.mem.canRead (work+24) 8 = true) :
    let t := beginState initial.pc state now s
    Replay initial.pc (continuation initial) s (beginTrace initial.pc work) t ∧
    Cursor initial 16 t ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧
    t.readReg64 (.gpr 20) = state + 233136 ∧ t.readReg64 (.gpr 21) = 32 ∧
    t.readReg64 (.gpr 19) = state ∧ t.readReg64 (.gpr 22) = now ∧ t.readReg64 (.gpr 28) = work := by
  have r0 := setup_call entry cur
  have c : Cursor initial 8 (setupCall initial.pc s) := ⟨rfl,cur.live,cur.image⟩
  obtain ⟨r1,d⟩ := readState_run entry c (congrArg (· + 8#64) arg) read8 g8
  obtain ⟨r2,e⟩ := readClock_run entry d (congrArg (· + 24#64) arg) read24 g24
  obtain ⟨r3,f⟩ := requests_run entry e
  exact ⟨((r0.append r1).append r2).append r3,f,rfl,rfl,rfl,rfl,rfl,rfl,arg⟩

theorem seed_run {initial s : State} {state : Word} {i : Input}
    (entry : SaveEntry initial) (cur : Cursor initial 35 s)
    (ptr : s.readReg64 (.gpr 19) = state) (clock : s.readReg64 (.gpr 22) = i.now) :
    let t := candidatesState initial.pc s
    Replay initial.pc (continuation initial) s (candidatesTrace initial.pc) t ∧
    Track initial t t (state+2096) i 0 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  obtain ⟨run,h⟩ := candidates_run entry cur
  refine ⟨run,⟨h,rfl,rfl,rfl,rfl,?_,rfl,rfl,clock⟩,rfl,rfl,rfl,rfl,rfl⟩
  change s.readReg64 (.gpr 19) + 2096#64 = (state+2096) + 0#64
  rw [ptr,BitVec.add_zero]
  rfl

theorem lookup_seed_run {initial s : State} {state : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 80 s)
    (ptr : s.readReg64 (.gpr 19) = state) :
    let t := lookupsState initial.pc s
    Replay initial.pc (continuation initial) s (lookupsTrace initial.pc) t ∧
    Cursor initial 86 t ∧
    t.readReg64 (.gpr 20) = state + 238000 ∧ t.readReg64 (.gpr 21) = 4 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  obtain ⟨run,h⟩ := lookups_run entry cur
  exact ⟨run,h,congrArg (· + 238000#64) ptr,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.Timers.ARM64
