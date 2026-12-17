import Proofs.Discv5LookupAdvanceARM64Gates

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def activeNext (flag : Address) : Site := if flag == 0#64 then 71 else 11

def activeTrace (base q : Address) : List Access :=
  [⟨sitePC base 9,some (q+32,8),none⟩,mark base 10]

def activeState (base flag : Address) (s : State) :=
  (s.writeReg64 (.gpr 9) flag).setPC (sitePC base (activeNext flag))

theorem active_run {initial s : State} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 9 s) (arg : s.readReg64 (.gpr 19) = q)
    (grant : s.mem.canRead (q+32) 8 = true) (value : s.mem.read64 (q+32) = flag) :
    Replay initial.pc (continuation initial) s (activeTrace initial.pc q) (activeState initial.pc flag s) ∧
      Cursor initial (activeNext flag) (activeState initial.pc flag s) := by
  let t := update s 9 flag (sitePC initial.pc 10)
  obtain ⟨load,ct⟩ := cur.load (j := 10) entry 9 19 32 (q+32) flag (by decide)
    (by rw [arg]) value rfl rfl grant
  have jump : (program initial.pc).evalInst instructions[10]! t = activeState initial.pc flag s := by
    change (if flag == 0#64 then t.setPC (sitePC initial.pc 10 + 244)
      else t.setPC (sitePC initial.pc 10 + 4#64)) = _
    rw [site_edge _ 10 71 _ rfl,site_edge _ 10 11 _ rfl]
    unfold activeState activeNext
    split <;> rfl
  have path := retire_at (current := t) entry 10 ct.image ct.live ct.pc jump
  exact ⟨load.append path,rfl,ct.live,ct.image⟩

end Discv5.LookupAdvance.ARM64
