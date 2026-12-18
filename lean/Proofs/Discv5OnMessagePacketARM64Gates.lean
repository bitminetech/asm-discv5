import Proofs.Discv5OnMessagePacketARM64Cells

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def noSessionJump (v : Address) := (v == 0#64)
def noSessionTarget (v : Address) : Site := if noSessionJump v then 29 else 14
def noSessionTrace (base : Address) := [mark base 13]

def noSessionState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (noSessionTarget v))

theorem noSession_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 13 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (noSessionTrace initial.pc)
      (noSessionState initial.pc v s) ∧ Cursor initial (noSessionTarget v) (noSessionState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[13]! s = (noSessionState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) then s.setPC (s.pc + 64)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (noSessionTarget v))
    rw [arg,cur.pc,site_edge _ 13 29 _ rfl,site_edge _ 13 14 _ rfl,noSessionTarget,noSessionJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 13 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def badTagJump (v : Address) := !(v == 0#64)
def badTagTarget (v : Address) : Site := if badTagJump v then 29 else 23
def badTagTrace (base : Address) := [mark base 22]

def badTagState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (badTagTarget v))

theorem badTag_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (badTagTrace initial.pc)
      (badTagState initial.pc v s) ∧ Cursor initial (badTagTarget v) (badTagState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[22]! s = (badTagState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) != true then s.setPC (s.pc + 28)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (badTagTarget v))
    rw [arg,cur.pc,site_edge _ 22 29 _ rfl,site_edge _ 22 23 _ rfl,badTagTarget,badTagJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 22 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def hasSlotJump (v : Address) := !(v == 0#64)
def hasSlotTarget (v : Address) : Site := if hasSlotJump v then 45 else 36
def hasSlotTrace (base : Address) := [mark base 35]

def hasSlotState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (hasSlotTarget v))

theorem hasSlot_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s) (arg : s.readReg64 (.gpr 21) = v) :
    Replay initial.pc (continuation initial) s (hasSlotTrace initial.pc)
      (hasSlotState initial.pc v s) ∧ Cursor initial (hasSlotTarget v) (hasSlotState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[35]! s = (hasSlotState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 21) == 0#64) != true then s.setPC (s.pc + 40)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (hasSlotTarget v))
    rw [arg,cur.pc,site_edge _ 35 45 _ rfl,site_edge _ 35 36 _ rfl,hasSlotTarget,hasSlotJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 35 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.OnMessagePacket.ARM64
