import Proofs.Discv5RequestEndARM64Choice

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def freeTrace (base q : Address) : List Access := [⟨sitePC base 10,none,some ((q+124#64),1)⟩]

def freeState (base q : Address) (s : State) :=
  putOctet s (sitePC base 11) (q+124#64) 0

theorem free_run {initial s : State} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 10 s) (arg : s.readReg64 (.gpr 19) = q)
    (grant : s.mem.canWrite (q+124#64) 1 = true)
    (sep : ¬(callerCode initial).Contains (q+124#64)) :
    Replay initial.pc (continuation initial) s (freeTrace initial.pc q) (freeState initial.pc q s) ∧
      Cursor initial 11 (freeState initial.pc q s) := by
  exact cur.store8 (j := 11) entry .xzr 19 124 (q+124#64) 0
    (congrArg (fun a => a+124#64) arg) rfl rfl rfl grant sep

def finishCheckTrace (base q : Address) : List Access := [⟨sitePC base 19,none,some ((q+108#64),1)⟩]

def finishCheckState (base q : Address) (s : State) :=
  putOctet s (sitePC base 20) (q+108#64) 0

theorem finishCheck_run {initial s : State} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 19 s) (arg : s.readReg64 (.gpr 22) = q)
    (grant : s.mem.canWrite (q+108#64) 1 = true)
    (sep : ¬(callerCode initial).Contains (q+108#64)) :
    Replay initial.pc (continuation initial) s (finishCheckTrace initial.pc q) (finishCheckState initial.pc q s) ∧
      Cursor initial 20 (finishCheckState initial.pc q s) := by
  exact cur.store8 (j := 20) entry .xzr 22 108 (q+108#64) 0
    (congrArg (fun a => a+108#64) arg) rfl rfl rfl grant sep

def setLiveTrace (base q : Address) : List Access := [⟨sitePC base 22,none,some ((q+106#64),1)⟩]

def setLiveState (base q : Address) (s : State) :=
  putOctet s (sitePC base 23) (q+106#64) 1

theorem setLive_run {initial s : State} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s) (arg : s.readReg64 (.gpr 22) = q)
    (input : s.readReg64 (.gpr 9) = 1)
    (grant : s.mem.canWrite (q+106#64) 1 = true)
    (sep : ¬(callerCode initial).Contains (q+106#64)) :
    Replay initial.pc (continuation initial) s (setLiveTrace initial.pc q) (setLiveState initial.pc q s) ∧
      Cursor initial 23 (setLiveState initial.pc q s) := by
  exact cur.store8 (j := 23) entry (.gpr 9) 22 106 (q+106#64) 1
    (congrArg (fun a => a+106#64) arg) (by rw [input]; rfl) rfl rfl grant sep

def resetCountTrace (base q : Address) : List Access := [⟨sitePC base 23,none,some ((q+107#64),1)⟩]

def resetCountState (base q : Address) (s : State) :=
  putOctet s (sitePC base 24) (q+107#64) 0

theorem resetCount_run {initial s : State} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s) (arg : s.readReg64 (.gpr 22) = q)
    (grant : s.mem.canWrite (q+107#64) 1 = true)
    (sep : ¬(callerCode initial).Contains (q+107#64)) :
    Replay initial.pc (continuation initial) s (resetCountTrace initial.pc q) (resetCountState initial.pc q s) ∧
      Cursor initial 24 (resetCountState initial.pc q s) := by
  exact cur.store8 (j := 24) entry .xzr 22 107 (q+107#64) 0
    (congrArg (fun a => a+107#64) arg) rfl rfl rfl grant sep

def setCountTrace (base q : Address) : List Access := [⟨sitePC base 27,none,some ((q+107#64),1)⟩]

def setCountState (base q v : Address) (s : State) :=
  putOctet s (sitePC base 28) (q+107#64) (v.truncate 8)

theorem setCount_run {initial s : State} {q v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s) (arg : s.readReg64 (.gpr 22) = q)
    (input : s.readReg64 (.gpr 9) = v)
    (grant : s.mem.canWrite (q+107#64) 1 = true)
    (sep : ¬(callerCode initial).Contains (q+107#64)) :
    Replay initial.pc (continuation initial) s (setCountTrace initial.pc q) (setCountState initial.pc q v s) ∧
      Cursor initial 28 (setCountState initial.pc q v s) := by
  exact cur.store8 (j := 28) entry (.gpr 9) 22 107 (q+107#64) (v.truncate 8)
    (congrArg (fun a => a+107#64) arg) (by rw [input]) rfl rfl grant sep

end Discv5.RequestEnd.ARM64
