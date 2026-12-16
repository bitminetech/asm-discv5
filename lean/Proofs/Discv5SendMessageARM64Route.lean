import Proofs.Discv5SendMessageARM64Session

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def matchedTrace (base : Address) := [mark base 43,mark base 44,mark base 45,mark base 46]

def matched (base : Address) (s : State) :=
  let a := update s 2 (s.readReg64 (.gpr 21)+72) (sitePC base 44)
  let b := update a 3 5472 (sitePC base 45)
  update b 3 (s.readReg64 (.gpr 28)+5472) (sitePC base 71)

theorem matched_run {initial s : State} (entry : SaveEntry initial) (c43 : Cursor initial 43 s) :
    Replay initial.pc (continuation initial) s (matchedTrace initial.pc) (matched initial.pc s) ∧
    Cursor initial 71 (matched initial.pc s) := by
  let a := update s 2 (s.readReg64 (.gpr 21)+72) (sitePC initial.pc 44)
  let b := update a 3 5472 (sitePC initial.pc 45)
  let t := update b 3 (s.readReg64 (.gpr 28)+5472) (sitePC initial.pc 46)
  obtain ⟨r43,c44⟩ := c43.reg (j := 44) entry 2 (s.readReg64 (.gpr 21)+72)
    (add_imm initial.pc s .x2 (.gpr 21) 72) rfl rfl
  obtain ⟨r44,c45⟩ := c44.reg (j := 45) entry 3 5472 rfl rfl rfl
  obtain ⟨r45,c46⟩ := c45.reg (j := 46) entry 3 (s.readReg64 (.gpr 28)+5472)
    (add_gpr initial.pc b .x3 (.gpr 28) .x3) rfl rfl
  have jump : (program initial.pc).evalInst instructions[46]! t = matched initial.pc s := by
    change t.setPC (t.pc+100#64) = _
    rw [show t.pc = sitePC initial.pc 46 from rfl,site_edge _ 46 71 _ rfl]
    rfl
  have r46 := retire_at (current := t) entry 46 c46.image c46.live c46.pc jump
  exact ⟨r43.append (r44.append (r45.append r46)),rfl,c43.live,c43.image⟩

def unmatchedTrace (base : Address) := [mark base 68,mark base 69,mark base 70]

def unmatched (base : Address) (s : State) :=
  let a := update s 2 13064 (sitePC base 69)
  let b := update a 2 (s.readReg64 (.gpr 28)+13064) (sitePC base 70)
  update b 3 (s.readReg64 (.gpr 24)) (sitePC base 71)

theorem unmatched_run {initial s : State} (entry : SaveEntry initial) (c68 : Cursor initial 68 s) :
    Replay initial.pc (continuation initial) s (unmatchedTrace initial.pc) (unmatched initial.pc s) ∧
    Cursor initial 71 (unmatched initial.pc s) := by
  let a := update s 2 13064 (sitePC initial.pc 69)
  let b := update a 2 (s.readReg64 (.gpr 28)+13064) (sitePC initial.pc 70)
  obtain ⟨r68,c69⟩ := c68.reg (j := 69) entry 2 13064 rfl rfl rfl
  obtain ⟨r69,c70⟩ := c69.reg (j := 70) entry 2 (s.readReg64 (.gpr 28)+13064)
    (add_gpr initial.pc a .x2 (.gpr 28) .x2) rfl rfl
  obtain ⟨r70,c71⟩ := c70.reg (j := 71) entry 3 (s.readReg64 (.gpr 24))
    (move_gpr initial.pc b .x3 (.gpr 24)) rfl rfl
  exact ⟨r68.append (r69.append r70),c71⟩

end Discv5.SendMessage.ARM64
