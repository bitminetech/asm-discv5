import Proofs.Discv5OnMessagePacketX86_64Cells

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def noSessionJump (v : Address) := (v == 0#64)
def noSessionTarget (v : Address) : Site := if noSessionJump v then 29 else 15
def noSessionTrace (base : Address) := [event base 13, event base 14]

def noSessionState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (noSessionTarget v))

theorem noSession_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 13 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 29) = true) :
    Replay initial.rip (continuation initial) s (noSessionTrace initial.rip)
      (noSessionState initial.rip v s) ∧ Cursor initial (noSessionTarget v) (noSessionState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 14) entry rfl rfl
  rw [arg] at hz
  have test : Cc.e.eval (testRax s (sitePC initial.rip 14)).flags = noSessionJump v := hz
  have path := ct.selectAt (yes := 29) (no := 15) entry 2 .e 61 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def badTagJump (v : Address) := !(v == 0#64)
def badTagTarget (v : Address) : Site := if badTagJump v then 29 else 23
def badTagTrace (base : Address) := [event base 21, event base 22]

def badTagState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (badTagTarget v))

theorem badTag_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 29) = true) :
    Replay initial.rip (continuation initial) s (badTagTrace initial.rip)
      (badTagState initial.rip v s) ∧ Cursor initial (badTagTarget v) (badTagState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 22) entry rfl rfl
  rw [arg] at hz
  have test : Cc.ne.eval (testRax s (sitePC initial.rip 22)).flags = badTagJump v := congrArg Bool.not hz
  have path := ct.selectAt (yes := 29) (no := 23) entry 2 .ne 22 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def hasSlotJump (v : Address) := !(v == 0#64)
def hasSlotTarget (v : Address) : Site := if hasSlotJump v then 46 else 37
def hasSlotTrace (base : Address) := [event base 35, event base 36]

def hasSlotState (base : Address) (v : Address) (s : Cpu) :=
  testR12 s (sitePC base (hasSlotTarget v))

theorem hasSlot_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s) (arg : s.regs.r12 = v)
    (valid : canonical (sitePC initial.rip 46) = true) :
    Replay initial.rip (continuation initial) s (hasSlotTrace initial.rip)
      (hasSlotState initial.rip v s) ∧ Cursor initial (hasSlotTarget v) (hasSlotState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testSlot (j := 36) entry rfl rfl
  rw [arg] at hz
  have test : Cc.ne.eval (testR12 s (sitePC initial.rip 36)).flags = hasSlotJump v := congrArg Bool.not hz
  have path := ct.selectAt (yes := 46) (no := 37) entry 2 .ne 33 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.OnMessagePacket.X86_64
