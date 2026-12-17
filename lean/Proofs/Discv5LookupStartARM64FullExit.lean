import Proofs.Discv5LookupStartARM64Nodes

namespace Discv5.LookupStart.ARM64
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

theorem full_exit {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 25] (s.setPC (sitePC initial.pc 51)) ∧
      Cursor initial 51 (s.setPC (sitePC initial.pc 51)) :=
  cur.jumpAt (j := 51) entry 104 rfl rfl

end Discv5.LookupStart.ARM64
