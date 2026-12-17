import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5RequestsResendARM64Advance

namespace Discv5.RequestsResend.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def markerJump (v : BitVec 8) := !(v == 1#8)
def markerTarget (v : BitVec 8) : Site := if markerJump v then 45 else 21

def markerFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~1#32) true).2

private theorem byteTest : ∀ v : BitVec 8, (!(markerFlags v).z) = markerJump v := by
  decide +kernel

def markerTrace (base slot : Address) : List Access :=
  [⟨sitePC base 18,some (slot+124,1),none⟩,mark base 19,mark base 20]

def marked (base : Address) (v : BitVec 8) (s : State) :=
  let t := update s 9 (v.zeroExtend 64) (sitePC base 19)
  (t.setPState (markerFlags v)).setPC (sitePC base (markerTarget v))

theorem marker_run {initial s : State} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 18 s) (arg : s.readReg64 (.gpr 20) = slot)
    (grant : s.mem.canRead (slot+124) 1 = true) (word : s.mem.read8 (slot+124) = v) :
    Replay initial.pc (continuation initial) s (markerTrace initial.pc slot) (marked initial.pc v s) ∧
      Cursor initial (markerTarget v) (marked initial.pc v s) := by
  let t := update s 9 (v.zeroExtend 64) (sitePC initial.pc 19)
  have effect : (program initial.pc).evalInst instructions[18]! s = t := by
    change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 20) 124)) s = _
    rw [Discv5.Model.NodeCount.ARM64.eval_load8 s 9 20 124 (by decide) (by rw [arg]; exact grant),
      cur.pc,site_edge _ 18 19 _ rfl,arg,word]
    rfl
  have a := retire_at entry 18 cur.image cur.live cur.pc effect
  change Replay _ _ _ [⟨s.pc,some (s.readReg64 (.gpr 20)+124,1),none⟩] _ at a
  rw [cur.pc,arg] at a
  let u := (t.setPState (markerFlags v)).setPC (sitePC initial.pc 20)
  have cmp : (program initial.pc).evalInst instructions[19]! t = u := by
    change (t.setPState (AddWithCarry32 ((((v.zeroExtend 64).setWidth 32).setWidth 64).setWidth 32) (~~~1#32) true).2).setPC
        (sitePC initial.pc 19 + 4#64) = _
    rw [site_edge _ 19 20 _ rfl]
    simp [u,markerFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have d := retire_at (current := t) entry 19 cur.image cur.live rfl cmp
  have test : (!u.pstate.z) = markerJump v := byteTest v
  have jump : (program initial.pc).evalInst instructions[20]! u = marked initial.pc v s := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 20 + 100)
      else u.setPC (sitePC initial.pc 20 + 4#64)) = u.setPC (sitePC initial.pc (markerTarget v))
    rw [test,site_edge _ 20 45 _ rfl,site_edge _ 20 21 _ rfl,markerTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 20 cur.image cur.live rfl jump
  exact ⟨a.append (d.append path),rfl,cur.live,cur.image⟩

end Discv5.RequestsResend.ARM64
