import Proofs.Discv5NodesSendARM64Branch

namespace Discv5.NodesSend.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def beginLoop (base : Address) (s : State) := update s 23 (s.readReg64 .x0) (sitePC base 19)

theorem begin_loop (entry : SaveEntry initial) (c : Cursor initial 18 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 18] (beginLoop initial.pc s) ∧
      Cursor initial 19 (beginLoop initial.pc s) :=
  c.reg (j := 19) entry 23 (s.readReg64 .x0) (move_gpr initial.pc s (.gpr 23) .x0) rfl rfl

def nextLoop (base : Address) (s : State) :=
  let t := update s 23 (s.readReg64 .x0) (sitePC base 31)
  update t 19 (t.readReg64 (.gpr 19)+1) (sitePC base 19)

def nextTrace (base : Address) := [mark base 30,mark base 31,mark base 32]

theorem next_loop (entry : SaveEntry initial) (c : Cursor initial 30 s) :
    Replay initial.pc (continuation initial) s (nextTrace initial.pc) (nextLoop initial.pc s) ∧
      Cursor initial 19 (nextLoop initial.pc s) := by
  let t := update s 23 (s.readReg64 .x0) (sitePC initial.pc 31)
  let u := update t 19 (t.readReg64 (.gpr 19)+1) (sitePC initial.pc 32)
  obtain ⟨a,ct⟩ := c.reg (j := 31) entry 23 (s.readReg64 .x0) (move_gpr initial.pc s (.gpr 23) .x0) rfl rfl
  obtain ⟨b,cu⟩ := ct.reg (j := 32) entry 19 (t.readReg64 (.gpr 19)+1)
    (add_imm initial.pc t (.gpr 19) (.gpr 19) 1) rfl rfl
  have jump : (program initial.pc).evalInst instructions[32]! u = nextLoop initial.pc s := by
    change u.setPC (sitePC initial.pc 32 + (-52#64)) = _
    rw [site_edge _ 32 19 _ rfl]
    rfl
  have d := retire_at (current := u) entry 32 cu.image cu.live cu.pc jump
  exact ⟨a.append (b.append d),rfl,c.live,c.image⟩

end Discv5.NodesSend.ARM64
