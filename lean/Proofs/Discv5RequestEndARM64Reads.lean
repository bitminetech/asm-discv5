import Proofs.Discv5RequestEndARM64Fields

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def purposeTrace (base q : Address) : List Access := [⟨sitePC base 11,some ((q+126#64),1),none⟩]

def purposeState (base : Address) (v : BitVec 8) (s : State) :=
  update s 21 (v.zeroExtend 64) (sitePC base 12)

theorem purpose_run {initial s : State} {q : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 11 s) (arg : s.readReg64 (.gpr 19) = q)
    (grant : s.mem.canRead (q+126#64) 1 = true)
    (word : s.mem.read8 (q+126#64) = v) :
    Replay initial.pc (continuation initial) s (purposeTrace initial.pc q) (purposeState initial.pc v s) ∧
      Cursor initial 12 (purposeState initial.pc v s) := by
  exact cur.load8 (j := 12) entry 21 19 126 (q+126#64) v (by decide)
    (congrArg (fun a => a+126#64) arg) word rfl rfl grant

def failureTrace (base q : Address) : List Access := [⟨sitePC base 25,some ((q+107#64),1),none⟩]

def failureState (base : Address) (v : BitVec 8) (s : State) :=
  update s 9 (v.zeroExtend 64) (sitePC base 26)

theorem failure_run {initial s : State} {q : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) (arg : s.readReg64 (.gpr 22) = q)
    (grant : s.mem.canRead (q+107#64) 1 = true)
    (word : s.mem.read8 (q+107#64) = v) :
    Replay initial.pc (continuation initial) s (failureTrace initial.pc q) (failureState initial.pc v s) ∧
      Cursor initial 26 (failureState initial.pc v s) := by
  exact cur.load8 (j := 26) entry 9 22 107 (q+107#64) v (by decide)
    (congrArg (fun a => a+107#64) arg) word rfl rfl grant

def liveTrace (base q : Address) : List Access := [⟨sitePC base 30,some ((q+106#64),1),none⟩]

def liveState (base : Address) (v : BitVec 8) (s : State) :=
  update s 10 (v.zeroExtend 64) (sitePC base 31)

theorem live_run {initial s : State} {q : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 30 s) (arg : s.readReg64 (.gpr 22) = q)
    (grant : s.mem.canRead (q+106#64) 1 = true)
    (word : s.mem.read8 (q+106#64) = v) :
    Replay initial.pc (continuation initial) s (liveTrace initial.pc q) (liveState initial.pc v s) ∧
      Cursor initial 31 (liveState initial.pc v s) := by
  exact cur.load8 (j := 31) entry 10 22 106 (q+106#64) v (by decide)
    (congrArg (fun a => a+106#64) arg) word rfl rfl grant

def indexTrace (base q : Address) : List Access := [⟨sitePC base 40,some ((q+127#64),1),none⟩]

def indexState (base : Address) (v : BitVec 8) (s : State) :=
  update s 9 (v.zeroExtend 64) (sitePC base 41)

theorem index_run {initial s : State} {q : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 40 s) (arg : s.readReg64 (.gpr 19) = q)
    (grant : s.mem.canRead (q+127#64) 1 = true)
    (word : s.mem.read8 (q+127#64) = v) :
    Replay initial.pc (continuation initial) s (indexTrace initial.pc q) (indexState initial.pc v s) ∧
      Cursor initial 41 (indexState initial.pc v s) := by
  exact cur.load8 (j := 41) entry 9 19 127 (q+127#64) v (by decide)
    (congrArg (fun a => a+127#64) arg) word rfl rfl grant

end Discv5.RequestEnd.ARM64
