import ImportedProofs.Discv5OnHandshake.ARM64Cells

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def missJump (v : Address) := (v == 0#64)
def missTarget (v : Address) : Site := if missJump v then 99 else 15
def missTrace (base : Address) := [mark base 14]

def missState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (missTarget v))

theorem miss_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 14 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (missTrace initial.pc)
      (missState initial.pc v s) ∧ Cursor initial (missTarget v) (missState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[14]! s = (missState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) then s.setPC (s.pc + 340)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (missTarget v))
    rw [arg,cur.pc,site_edge _ 14 99 _ rfl,site_edge _ 14 15 _ rfl,missTarget,missJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 14 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def absentRecordJump (v : Address) := (v == 0#64)
def absentRecordTarget (v : Address) : Site := if absentRecordJump v then 38 else 19
def absentRecordTrace (base : Address) := [mark base 18]

def absentRecordState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (absentRecordTarget v))

theorem absentRecord_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 18 s) (arg : s.readReg64 (.gpr 9) = v) :
    Replay initial.pc (continuation initial) s (absentRecordTrace initial.pc)
      (absentRecordState initial.pc v s) ∧ Cursor initial (absentRecordTarget v) (absentRecordState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[18]! s = (absentRecordState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 9) == 0#64) then s.setPC (s.pc + 80)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (absentRecordTarget v))
    rw [arg,cur.pc,site_edge _ 18 38 _ rfl,site_edge _ 18 19 _ rfl,absentRecordTarget,absentRecordJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 18 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def decodeFailedJump (v : Address) := !(v == 0#64)
def decodeFailedTarget (v : Address) : Site := if decodeFailedJump v then 99 else 28
def decodeFailedTrace (base : Address) := [mark base 27]

def decodeFailedState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (decodeFailedTarget v))

theorem decodeFailed_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (decodeFailedTrace initial.pc)
      (decodeFailedState initial.pc v s) ∧ Cursor initial (decodeFailedTarget v) (decodeFailedState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[27]! s = (decodeFailedState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) != true then s.setPC (s.pc + 288)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (decodeFailedTarget v))
    rw [arg,cur.pc,site_edge _ 27 99 _ rfl,site_edge _ 27 28 _ rfl,decodeFailedTarget,decodeFailedJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 27 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def idMismatchJump (v : Address) := (v == 0#64)
def idMismatchTarget (v : Address) : Site := if idMismatchJump v then 99 else 34
def idMismatchTrace (base : Address) := [mark base 33]

def idMismatchState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (idMismatchTarget v))

theorem idMismatch_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 33 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (idMismatchTrace initial.pc)
      (idMismatchState initial.pc v s) ∧ Cursor initial (idMismatchTarget v) (idMismatchState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[33]! s = (idMismatchState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) then s.setPC (s.pc + 264)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (idMismatchTarget v))
    rw [arg,cur.pc,site_edge _ 33 99 _ rfl,site_edge _ 33 34 _ rfl,idMismatchTarget,idMismatchJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 33 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def noPeerJump (v : Address) := (v == 0#64)
def noPeerTarget (v : Address) : Site := if noPeerJump v then 99 else 42
def noPeerTrace (base : Address) := [mark base 41]

def noPeerState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (noPeerTarget v))

theorem noPeer_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (noPeerTrace initial.pc)
      (noPeerState initial.pc v s) ∧ Cursor initial (noPeerTarget v) (noPeerState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[41]! s = (noPeerState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) then s.setPC (s.pc + 232)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (noPeerTarget v))
    rw [arg,cur.pc,site_edge _ 41 99 _ rfl,site_edge _ 41 42 _ rfl,noPeerTarget,noPeerJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 41 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def badIdentityJump (v : Address) := !(v == 0#64)
def badIdentityTarget (v : Address) : Site := if badIdentityJump v then 99 else 51
def badIdentityTrace (base : Address) := [mark base 50]

def badIdentityState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (badIdentityTarget v))

theorem badIdentity_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 50 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (badIdentityTrace initial.pc)
      (badIdentityState initial.pc v s) ∧ Cursor initial (badIdentityTarget v) (badIdentityState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[50]! s = (badIdentityState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) != true then s.setPC (s.pc + 196)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (badIdentityTarget v))
    rw [arg,cur.pc,site_edge _ 50 99 _ rfl,site_edge _ 50 51 _ rfl,badIdentityTarget,badIdentityJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 50 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def badKeyJump (v : Address) := !(v == 0#64)
def badKeyTarget (v : Address) : Site := if badKeyJump v then 99 else 73
def badKeyTrace (base : Address) := [mark base 72]

def badKeyState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (badKeyTarget v))

theorem badKey_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 72 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (badKeyTrace initial.pc)
      (badKeyState initial.pc v s) ∧ Cursor initial (badKeyTarget v) (badKeyState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[72]! s = (badKeyState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) != true then s.setPC (s.pc + 108)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (badKeyTarget v))
    rw [arg,cur.pc,site_edge _ 72 99 _ rfl,site_edge _ 72 73 _ rfl,badKeyTarget,badKeyJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 72 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def badTagJump (v : Address) := !(v == 0#64)
def badTagTarget (v : Address) : Site := if badTagJump v then 99 else 82
def badTagTrace (base : Address) := [mark base 81]

def badTagState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (badTagTarget v))

theorem badTag_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 81 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (badTagTrace initial.pc)
      (badTagState initial.pc v s) ∧ Cursor initial (badTagTarget v) (badTagState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[81]! s = (badTagState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) != true then s.setPC (s.pc + 72)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (badTagTarget v))
    rw [arg,cur.pc,site_edge _ 81 99 _ rfl,site_edge _ 81 82 _ rfl,badTagTarget,badTagJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 81 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def cachedJump (v : Address) := (v == 0#64)
def cachedTarget (v : Address) : Site := if cachedJump v then 97 else 92
def cachedTrace (base : Address) := [mark base 91]

def cachedState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (cachedTarget v))

theorem cached_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 91 s) (arg : s.readReg64 (.gpr 23) = v) :
    Replay initial.pc (continuation initial) s (cachedTrace initial.pc)
      (cachedState initial.pc v s) ∧ Cursor initial (cachedTarget v) (cachedState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[91]! s = (cachedState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 23) == 0#64) then s.setPC (s.pc + 24)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (cachedTarget v))
    rw [arg,cur.pc,site_edge _ 91 97 _ rfl,site_edge _ 91 92 _ rfl,cachedTarget,cachedJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 91 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.OnHandshake.ARM64
