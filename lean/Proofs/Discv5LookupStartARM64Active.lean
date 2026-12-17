import Proofs.Discv5LookupStartARM64Word

namespace Discv5.LookupStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def activeNext (flag : Address) : Site := if flag == 0#64 then 26 else 18

def activeTrace (base q : Address) : List Access :=
  [⟨sitePC base 16,some (q+32,8),none⟩,mark base 17]

def activeState (base flag : Address) (s : State) :=
  (s.writeReg64 (.gpr 9) flag).setPC (sitePC base (activeNext flag))

theorem active_run {initial s : State} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 16 s) (arg : s.readReg64 (.gpr 20) = q)
    (grant : s.mem.canRead (q+32) 8 = true) (value : s.mem.read64 (q+32) = flag) :
    Replay initial.pc (continuation initial) s (activeTrace initial.pc q) (activeState initial.pc flag s) ∧
      Cursor initial (activeNext flag) (activeState initial.pc flag s) := by
  let t := update s 9 flag (sitePC initial.pc 17)
  obtain ⟨load,ct⟩ := cur.load (j := 17) entry 9 20 32 (q+32) flag (by decide)
    (by rw [arg]) value rfl rfl grant
  have jump : (program initial.pc).evalInst instructions[17]! t = activeState initial.pc flag s := by
    change (if flag == 0#64 then t.setPC (sitePC initial.pc 17 + 36)
      else t.setPC (sitePC initial.pc 17 + 4#64)) = _
    rw [site_edge _ 17 26 _ rfl,site_edge _ 17 18 _ rfl]
    unfold activeState activeNext
    split <;> rfl
  have path := retire_at (current := t) entry 17 ct.image ct.live ct.pc jump
  exact ⟨load.append path,rfl,ct.live,ct.image⟩

end Discv5.LookupStart.ARM64
