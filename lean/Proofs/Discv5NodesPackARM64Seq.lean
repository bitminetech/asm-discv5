import Proofs.Discv5NodesPackARM64Read

namespace Discv5.NodesPack.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def init (base : Address) (s : State) :=
  let t := update s 28 (s.readReg64 (.gpr 0)) (sitePC base 8)
  let u := update t 19 (t.readReg64 (.gpr 1)) (sitePC base 9)
  let v := update u 20 (u.readReg64 (.gpr 2)) (sitePC base 10)
  let w := update v 21 (v.readReg64 (.gpr 3)) (sitePC base 11)
  let z := update w 22 0 (sitePC base 12)
  let v6 := update z 23 0 (sitePC base 13)
  v6

def initTrace (base : Address) : List Access := [mark base 7,mark base 8,mark base 9,mark base 10,mark base 11,mark base 12]

theorem init_run (entry : SaveEntry initial) (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (initTrace initial.pc) (init initial.pc s) ∧
      Cursor initial 13 (init initial.pc s) := by
  let t := update s 28 (s.readReg64 (.gpr 0)) (sitePC initial.pc 8)
  let u := update t 19 (t.readReg64 (.gpr 1)) (sitePC initial.pc 9)
  let v := update u 20 (u.readReg64 (.gpr 2)) (sitePC initial.pc 10)
  let w := update v 21 (v.readReg64 (.gpr 3)) (sitePC initial.pc 11)
  let z := update w 22 0 (sitePC initial.pc 12)
  obtain ⟨r0,c1⟩ := cur.reg (j := 8) entry 28 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 28) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 9) entry 19 (t.readReg64 (.gpr 1))
    (move_gpr initial.pc t (.gpr 19) (.gpr 1)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 10) entry 20 (u.readReg64 (.gpr 2))
    (move_gpr initial.pc u (.gpr 20) (.gpr 2)) rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 11) entry 21 (v.readReg64 (.gpr 3))
    (move_gpr initial.pc v (.gpr 21) (.gpr 3)) rfl rfl
  obtain ⟨r4,c5⟩ := c4.reg (j := 12) entry 22 0
    rfl rfl rfl
  obtain ⟨r5,c6⟩ := c5.reg (j := 13) entry 23 0
    rfl rfl rfl
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),c6⟩

def beginGroup (base : Address) (s : State) :=
  let t := update s 24 (s.readReg64 (.gpr 22)) (sitePC base 14)
  let u := update t 25 0 (sitePC base 15)
  u

def beginGroupTrace (base : Address) : List Access := [mark base 13,mark base 14]

theorem beginGroup_run (entry : SaveEntry initial) (cur : Cursor initial 13 s) :
    Replay initial.pc (continuation initial) s (beginGroupTrace initial.pc) (beginGroup initial.pc s) ∧
      Cursor initial 15 (beginGroup initial.pc s) := by
  let t := update s 24 (s.readReg64 (.gpr 22)) (sitePC initial.pc 14)
  obtain ⟨r0,c1⟩ := cur.reg (j := 14) entry 24 (s.readReg64 (.gpr 22))
    (move_gpr initial.pc s (.gpr 24) (.gpr 22)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 15) entry 25 0
    rfl rfl rfl
  exact ⟨r0.append (r1),c2⟩

def countGroup (base : Address) (s : State) :=
  let t := update s 23 (s.readReg64 (.gpr 23)+1) (sitePC base 29)
  t

def countGroupTrace (base : Address) : List Access := [mark base 28]

theorem countGroup_run (entry : SaveEntry initial) (cur : Cursor initial 28 s) :
    Replay initial.pc (continuation initial) s (countGroupTrace initial.pc) (countGroup initial.pc s) ∧
      Cursor initial 29 (countGroup initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 29) entry 23 (s.readReg64 (.gpr 23)+1)
    (add_imm initial.pc s (.gpr 23) (.gpr 23) 1) rfl rfl
  exact ⟨r0,c1⟩

def result (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 23)) (sitePC base 39)
  t

def resultTrace (base : Address) : List Access := [mark base 38]

theorem result_run (entry : SaveEntry initial) (cur : Cursor initial 38 s) :
    Replay initial.pc (continuation initial) s (resultTrace initial.pc) (result initial.pc s) ∧
      Cursor initial 39 (result initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 39) entry 0 (s.readReg64 (.gpr 23))
    (move_gpr initial.pc s (.gpr 0) (.gpr 23)) rfl rfl
  exact ⟨r0,c1⟩

end Discv5.NodesPack.ARM64
