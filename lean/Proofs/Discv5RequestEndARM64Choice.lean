import Proofs.Discv5RequestEndARM64Octet

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


theorem Cursor.jumpAt {initial s : State} {i j : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i s) (delta : Address)
    (op : instructions[i.val]! = .b delta)
    (edge : BitVec.ofNat 64 (4*i.val)+delta = BitVec.ofNat 64 (4*j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [mark initial.pc i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      s.setPC (sitePC initial.pc j) := by
    rw [op]
    change s.setPC (s.pc + delta) = _
    rw [cur.pc,site_edge _ i j _ edge]
  have path := retire_at (current := s) entry i cur.image cur.live cur.pc effect
  rw [op,show observe s (.b delta) = mark initial.pc i from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

theorem success_exit {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 24 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 24] (s.setPC (sitePC initial.pc 64)) ∧
      Cursor initial 64 (s.setPC (sitePC initial.pc 64)) :=
  cur.jumpAt (j := 64) entry 160 rfl rfl

theorem removal_exit {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 37 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 37] (s.setPC (sitePC initial.pc 64)) ∧
      Cursor initial 64 (s.setPC (sitePC initial.pc 64)) :=
  cur.jumpAt (j := 64) entry 108 rfl rfl

def statusTarget (answer : Address) : Site := if (answer == 0#64) then 25 else 21
def statusTrace (base : Address) := [mark base 20]
def statusState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (statusTarget answer))

theorem status_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 20 s) (arg : s.readReg64 (.gpr 20) = answer) :
    Replay initial.pc (continuation initial) s (statusTrace initial.pc) (statusState initial.pc answer s) ∧
      Cursor initial (statusTarget answer) (statusState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 20) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[20]! t = (statusState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 20) == 0#64 then t.setPC (s.pc + 20)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (statusTarget answer))
    rw [test,cur.pc,site_edge _ 20 25 _ rfl,site_edge _ 20 21 _ rfl,statusTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 20 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.RequestEnd.ARM64
