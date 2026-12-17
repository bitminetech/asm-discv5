import Proofs.Discv5RequestStartARM64Calls

namespace Discv5.RequestStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {s t : State}
variable {base stop : Address} {u : State} {xs ys : List Access}

theorem Replay.segment_unique (left : Replay base stop s xs t)
    (right : Replay base stop s ys u) (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction left generalizing ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at size
  | next _ _ fetch _ ih =>
    cases right with
    | done => simp at size
    | next _ _ fetch' tail =>
      rw [fetch] at fetch'
      cases fetch'
      have h := ih tail (Nat.succ.inj size)
      exact ⟨h.1,congrArg (_ :: ·) h.2⟩

variable {initial s : State}

def setupCall (base : Address) (s : State) :=
  let t := update s 28 (s.readReg64 (.gpr 0)) (sitePC base 8)
  let u := update t 19 (t.readReg64 (.gpr 1)) (sitePC base 9)
  let v := update u 20 (u.readReg64 (.gpr 2)) (sitePC base 10)
  let w := update v 21 (v.readReg64 (.gpr 3)) (sitePC base 11)
  let z := update w 22 (w.readReg64 (.gpr 4)) (sitePC base 12)
  z

def setupEvents (base : Address) : List Access :=
  [mark base 7,mark base 8,mark base 9,mark base 10,mark base 11]

theorem setup_call (entry : SaveEntry initial) (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (setupEvents initial.pc) (setupCall initial.pc s) := by
  let t := update s 28 (s.readReg64 (.gpr 0)) (sitePC initial.pc 8)
  let u := update t 19 (t.readReg64 (.gpr 1)) (sitePC initial.pc 9)
  let v := update u 20 (u.readReg64 (.gpr 2)) (sitePC initial.pc 10)
  let w := update v 21 (v.readReg64 (.gpr 3)) (sitePC initial.pc 11)
  obtain ⟨r0,c1⟩ := cur.reg (j := 8) entry 28 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 28) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 9) entry 19 (t.readReg64 (.gpr 1))
    (move_gpr initial.pc t (.gpr 19) (.gpr 1)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 10) entry 20 (u.readReg64 (.gpr 2))
    (move_gpr initial.pc u (.gpr 20) (.gpr 2)) rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 11) entry 21 (v.readReg64 (.gpr 3))
    (move_gpr initial.pc v (.gpr 21) (.gpr 3)) rfl rfl
  obtain ⟨r4,c5⟩ := c4.reg (j := 12) entry 22 (w.readReg64 (.gpr 4))
    (move_gpr initial.pc w (.gpr 22) (.gpr 4)) rfl rfl
  exact r0.append (r1.append (r2.append (r3.append (r4))))

end Discv5.RequestStart.ARM64
