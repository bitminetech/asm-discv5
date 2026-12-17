import Proofs.Discv5RequestStartARM64Marker

namespace Discv5.RequestStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def fullTrace (base : Address) := [mark base 24,mark base 25]
def full (base : Address) (s : State) := update s 0 0 (sitePC base 64)
def found (base : Address) (s : State) := update s 0 (s.readReg64 (.gpr 23)) (sitePC base 64)

theorem full_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 24 s) :
    Replay initial.pc (continuation initial) s (fullTrace initial.pc) (full initial.pc s) ∧
      Cursor initial 64 (full initial.pc s) := by
  let t := update s 0 0 (sitePC initial.pc 25)
  obtain ⟨a,ct⟩ := cur.reg (j := 25) entry 0 0 rfl rfl rfl
  have jump : (program initial.pc).evalInst instructions[25]! t = full initial.pc s := by
    change t.setPC (sitePC initial.pc 25 + 156#64) = _
    rw [site_edge _ 25 64 _ rfl]
    rfl
  have b := retire_at (current := t) entry 25 cur.image cur.live rfl jump
  exact ⟨a.append b,rfl,cur.live,cur.image⟩

theorem found_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 63 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 63] (found initial.pc s) ∧
      Cursor initial 64 (found initial.pc s) :=
  cur.reg (j := 64) entry 0 _ (move_gpr initial.pc s (.gpr 0) (.gpr 23)) rfl rfl

end Discv5.RequestStart.ARM64
