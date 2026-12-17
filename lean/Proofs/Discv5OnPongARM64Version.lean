import Proofs.Discv5OnPongARM64Widths
namespace Discv5.OnPong.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

def familyValue (pos : Address) : Address := if pos = 4#64 then 4 else 6

def familyState (base pos : Address) (s : State) :=
  let t := (s.setPState (compareFlags pos 4)).setPC (sitePC base 61)
  update t 9 (familyValue pos) (sitePC base 62)

def familyTrace (base : Address) := [mark base 60,mark base 61]

theorem family_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 60 s) (count : s.readReg64 (.gpr 24) = pos)
    (four : s.readReg64 (.gpr 9) = 4#64) (six : s.readReg64 (.gpr 10) = 6#64) :
    Replay initial.pc (continuation initial) s (familyTrace initial.pc) (familyState initial.pc pos s) ∧
      Cursor initial 62 (familyState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 4)).setPC (sitePC initial.pc 61)
  have effect : (program initial.pc).evalInst instructions[60]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 24)) 4)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 60 61 _ rfl]
  have cmp := retire_at (current := s) entry 60 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(60 : Site).val]! = mark initial.pc 60 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have ct : Cursor initial 61 t := ⟨rfl,cur.live,cur.image⟩
  have op : (program initial.pc).evalInst instructions[61]! t =
      (t.writeReg64 (.gpr 9) (familyValue pos)).advancePC := by
    change (t.writeReg64 (.gpr 9) (if (compareFlags pos 4).z then s.readReg64 (.gpr 9)
        else s.readReg64 (.gpr 10))).advancePC = _
    rw [four,six,compare_zero]
    simp [familyValue]
  obtain ⟨d,cd⟩ := ct.reg (j := 62) entry 9 (familyValue pos) op rfl rfl
  exact ⟨cmp.append d,cd⟩

end Discv5.OnPong.ARM64
