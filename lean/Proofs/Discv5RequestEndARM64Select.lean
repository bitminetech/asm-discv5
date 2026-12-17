import Proofs.Discv5CloserARM64
import Proofs.Discv5RequestEndARM64Scale

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def replyCode (ok : Address) : Address := if ok == 0#64 then 3 else 2

open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

def selecting (base ok : Address) (s : State) :=
  let t := update s 9 3 (sitePC base 57)
  let u := update t 10 2 (sitePC base 58)
  (u.setPState (compareFlags ok 0)).setPC (sitePC base 59)

def selected (base ok : Address) (s : State) :=
  update (selecting base ok s) 9 (replyCode ok) (sitePC base 60)

def selectTrace (base : Address) := [mark base 56,mark base 57,mark base 58,mark base 59]

theorem select_run {initial s : State} {ok : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s) (arg : s.readReg64 (.gpr 20) = ok) :
    Replay initial.pc (continuation initial) s (selectTrace initial.pc) (selected initial.pc ok s) ∧
      Cursor initial 60 (selected initial.pc ok s) := by
  let t := update s 9 3 (sitePC initial.pc 57)
  let u := update t 10 2 (sitePC initial.pc 58)
  let w := selecting initial.pc ok s
  obtain ⟨a,ct⟩ := cur.reg (j := 57) entry 9 3 rfl rfl rfl
  obtain ⟨b,cu⟩ := ct.reg (j := 58) entry 10 2 rfl rfl rfl
  have cmp : (program initial.pc).evalInst instructions[58]! u = w := by
    change (u.setPState (compareFlags (s.readReg64 (.gpr 20)) 0)).setPC
      (sitePC initial.pc 58 + 4#64) = _
    rw [arg,site_edge _ 58 59 _ rfl]
    rfl
  have c := retire_at (current := u) entry 58 cur.image cur.live rfl cmp
  have cw : Cursor initial 59 w := ⟨rfl,cur.live,cur.image⟩
  have op : (program initial.pc).evalInst instructions[59]! w =
      (w.writeReg64 (.gpr 9) (replyCode ok)).advancePC := by
    have z : (if !(compareFlags ok 0).z then 2#64 else 3#64) = replyCode ok := by
      rw [compare_zero]
      by_cases h : ok = 0#64 <;> simp [replyCode,h]
    rw [← z]
    rfl
  obtain ⟨d,cd⟩ := cw.reg (j := 60) entry 9 (replyCode ok) op rfl rfl
  exact ⟨a.append (b.append (c.append d)),cd⟩

end Discv5.RequestEnd.ARM64
