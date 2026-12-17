import Proofs.Discv5NodesPackARM64Limit

namespace Discv5.NodesPack.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def nextLoop (base : Address) (s : State) :=
  let t := update s 25 (s.readReg64 (.gpr 9)) (sitePC base 26)
  update t 22 (t.readReg64 (.gpr 22)+1) (sitePC base 15)

def nextTrace (base : Address) := [mark base 25,mark base 26,mark base 27]

theorem next_loop (entry : SaveEntry initial) (c : Cursor initial 25 s) :
    Replay initial.pc (continuation initial) s (nextTrace initial.pc) (nextLoop initial.pc s) ∧
      Cursor initial 15 (nextLoop initial.pc s) := by
  let t := update s 25 (s.readReg64 (.gpr 9)) (sitePC initial.pc 26)
  let u := update t 22 (t.readReg64 (.gpr 22)+1) (sitePC initial.pc 27)
  obtain ⟨a,ct⟩ := c.reg (j := 26) entry 25 (s.readReg64 (.gpr 9)) (move_gpr initial.pc s (.gpr 25) (.gpr 9)) rfl rfl
  obtain ⟨b,cu⟩ := ct.reg (j := 27) entry 22 (t.readReg64 (.gpr 22)+1)
    (add_imm initial.pc t (.gpr 22) (.gpr 22) 1) rfl rfl
  have jump : (program initial.pc).evalInst instructions[27]! u = nextLoop initial.pc s := by
    change u.setPC (sitePC initial.pc 27 + (-48#64)) = _
    rw [site_edge _ 27 15 _ rfl]
    rfl
  have d := retire_at (current := u) entry 27 cu.image cu.live cu.pc jump
  exact ⟨a.append (b.append d),rfl,c.live,c.image⟩

end Discv5.NodesPack.ARM64
