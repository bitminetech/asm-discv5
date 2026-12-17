import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5OnFindNodeARM64Range

namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def markerJump (v : BitVec 8) := !(v == 1#8)
def markerTarget (v : BitVec 8) : Site := if markerJump v then 87 else 75

def markerFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~1#32) true).2

private theorem byteTest : ∀ v : BitVec 8, (!(markerFlags v).z) = markerJump v := by
  decide +kernel

def markerTrace (base slot : Address) : List Access :=
  [⟨sitePC base 72,some (slot+104,1),none⟩,mark base 73,mark base 74]

def marked (base : Address) (v : BitVec 8) (s : State) :=
  let t := update s 9 (v.zeroExtend 64) (sitePC base 73)
  (t.setPState (markerFlags v)).setPC (sitePC base (markerTarget v))

theorem marker_run {initial s : State} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 72 s) (arg : s.readReg64 (.gpr 25) = slot)
    (grant : s.mem.canRead (slot+104) 1 = true) (word : s.mem.read8 (slot+104) = v) :
    Replay initial.pc (continuation initial) s (markerTrace initial.pc slot) (marked initial.pc v s) ∧
      Cursor initial (markerTarget v) (marked initial.pc v s) := by
  let t := update s 9 (v.zeroExtend 64) (sitePC initial.pc 73)
  have effect : (program initial.pc).evalInst instructions[72]! s = t := by
    change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 25) 104)) s = _
    rw [Discv5.Model.NodeCount.ARM64.eval_load8 s 9 25 104 (by decide) (by rw [arg]; exact grant),
      cur.pc,site_edge _ 72 73 _ rfl,arg,word]
    rfl
  have a := retire_at entry 72 cur.image cur.live cur.pc effect
  change Replay _ _ _ [⟨s.pc,some (s.readReg64 (.gpr 25)+104,1),none⟩] _ at a
  rw [cur.pc,arg] at a
  let u := (t.setPState (markerFlags v)).setPC (sitePC initial.pc 74)
  have cmp : (program initial.pc).evalInst instructions[73]! t = u := by
    change (t.setPState (AddWithCarry32 ((((v.zeroExtend 64).setWidth 32).setWidth 64).setWidth 32) (~~~1#32) true).2).setPC
        (sitePC initial.pc 73 + 4#64) = _
    rw [site_edge _ 73 74 _ rfl]
    simp [u,markerFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have d := retire_at (current := t) entry 73 cur.image cur.live rfl cmp
  have test : (!u.pstate.z) = markerJump v := byteTest v
  have jump : (program initial.pc).evalInst instructions[74]! u = marked initial.pc v s := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 74 + 52)
      else u.setPC (sitePC initial.pc 74 + 4#64)) = u.setPC (sitePC initial.pc (markerTarget v))
    rw [test,site_edge _ 74 87 _ rfl,site_edge _ 74 75 _ rfl,markerTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 74 cur.image cur.live rfl jump
  exact ⟨a.append (d.append path),rfl,cur.live,cur.image⟩

end Discv5.OnFindNode.ARM64
