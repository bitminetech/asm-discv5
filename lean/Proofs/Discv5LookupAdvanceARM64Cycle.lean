import Proofs.Discv5LookupAdvanceARM64Control

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def countStepTrace (base : Address) := [mark base 31,mark base 32]

def countStep (base : Address) (s : State) :=
  let t := update s 21 (s.readReg64 (.gpr 21)+1) (sitePC base 32)
  t.setPC (sitePC base 22)

theorem countStep_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 31 s) :
    Replay initial.pc (continuation initial) s (countStepTrace initial.pc) (countStep initial.pc s) ∧
      Cursor initial 22 (countStep initial.pc s) := by
  obtain ⟨a,ct⟩ := cur.bump (j := 32) entry 21 rfl rfl
  obtain ⟨b,cu⟩ := ct.jumpAt (j := 22) entry (-40) rfl rfl
  exact ⟨a.append b,cu⟩

def resetPassTrace (base : Address) := [mark base 33,mark base 34]

def resetPass (base : Address) (s : State) :=
  let t := update s 21 0 (sitePC base 34)
  update t 23 0 (sitePC base 35)

theorem resetPass_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 33 s) :
    Replay initial.pc (continuation initial) s (resetPassTrace initial.pc) (resetPass initial.pc s) ∧
      Cursor initial 35 (resetPass initial.pc s) := by
  obtain ⟨a,ct⟩ := cur.reg (j := 34) entry 21 0 rfl rfl rfl
  obtain ⟨b,cu⟩ := ct.reg (j := 35) entry 23 0 rfl rfl rfl
  exact ⟨a.append b,cu⟩

def askStepTrace (base : Address) := [mark base 62,mark base 63]

def askStep (base : Address) (s : State) :=
  let t := update s 21 (s.readReg64 (.gpr 21)+1) (sitePC base 63)
  t.setPC (sitePC base 35)

theorem askStep_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 62 s) :
    Replay initial.pc (continuation initial) s (askStepTrace initial.pc) (askStep initial.pc s) ∧
      Cursor initial 35 (askStep initial.pc s) := by
  obtain ⟨a,ct⟩ := cur.bump (j := 63) entry 21 rfl rfl
  obtain ⟨b,cu⟩ := ct.jumpAt (j := 35) entry (-112) rfl rfl
  exact ⟨a.append b,cu⟩

def launchedTrace (base : Address) := [mark base 59,mark base 60]

def launched (base : Address) (s : State) :=
  let t := update s 20 (s.readReg64 (.gpr 20)+1) (sitePC base 60)
  t.setPC (sitePC base 62)

theorem launched_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 59 s) :
    Replay initial.pc (continuation initial) s (launchedTrace initial.pc) (launched initial.pc s) ∧
      Cursor initial 62 (launched initial.pc s) := by
  obtain ⟨a,ct⟩ := cur.bump (j := 60) entry 20 rfl rfl
  obtain ⟨b,cu⟩ := ct.jumpAt (j := 62) entry (8) rfl rfl
  exact ⟨a.append b,cu⟩

def delayedTrace (base : Address) := [mark base 61]

def delayed (base : Address) (s : State) :=
  let t := update s 23 (s.readReg64 (.gpr 23)+1) (sitePC base 62)
  t

theorem delayed_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 61 s) :
    Replay initial.pc (continuation initial) s (delayedTrace initial.pc) (delayed initial.pc s) ∧
      Cursor initial 62 (delayed initial.pc s) := by
  obtain ⟨a,ct⟩ := cur.bump (j := 62) entry 23 rfl rfl
  exact ⟨a,ct⟩

end Discv5.LookupAdvance.ARM64
