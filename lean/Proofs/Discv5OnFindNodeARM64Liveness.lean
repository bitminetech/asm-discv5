import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5OnFindNodeARM64Member

namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def inactiveJump (v : BitVec 8) := (v == 0#8)
def inactiveTarget (v : BitVec 8) : Site := if inactiveJump v then 87 else 77

private theorem liveTest : ∀ v : BitVec 8,
    (((v.zeroExtend 64).setWidth 32).setWidth 64 == 0#64) = inactiveJump v := by
  decide +kernel

def inactiveTrace (base slot : Address) : List Access :=
  [⟨sitePC base 75,some (slot+106,1),none⟩,mark base 76]

def checkedLive (base : Address) (v : BitVec 8) (s : State) :=
  let t := update s 9 (v.zeroExtend 64) (sitePC base 76)
  t.setPC (sitePC base (inactiveTarget v))

theorem inactive_run {initial s : State} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 75 s) (arg : s.readReg64 (.gpr 25) = slot)
    (grant : s.mem.canRead (slot+106) 1 = true) (word : s.mem.read8 (slot+106) = v) :
    Replay initial.pc (continuation initial) s (inactiveTrace initial.pc slot) (checkedLive initial.pc v s) ∧
      Cursor initial (inactiveTarget v) (checkedLive initial.pc v s) := by
  let t := update s 9 (v.zeroExtend 64) (sitePC initial.pc 76)
  have effect : (program initial.pc).evalInst instructions[75]! s = t := by
    change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 25) 106)) s = _
    rw [Discv5.Model.NodeCount.ARM64.eval_load8 s 9 25 106 (by decide) (by rw [arg]; exact grant),
      cur.pc,site_edge _ 75 76 _ rfl,arg,word]
    rfl
  have a := retire_at entry 75 cur.image cur.live cur.pc effect
  change Replay _ _ _ [⟨s.pc,some (s.readReg64 (.gpr 25)+106,1),none⟩] _ at a
  rw [cur.pc,arg] at a
  have jump : (program initial.pc).evalInst instructions[76]! t = checkedLive initial.pc v s := by
    change (if ((v.zeroExtend 64).setWidth 32).setWidth 64 == 0#64 then t.setPC (sitePC initial.pc 76 + 44)
      else t.setPC (sitePC initial.pc 76 + 4#64)) = t.setPC (sitePC initial.pc (inactiveTarget v))
    rw [liveTest,site_edge _ 76 87 _ rfl,site_edge _ 76 77 _ rfl,inactiveTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 76 cur.image cur.live rfl jump
  exact ⟨a.append path,rfl,cur.live,cur.image⟩

end Discv5.OnFindNode.ARM64
