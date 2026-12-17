import Proofs.Discv5OnFindNodeARM64Index
import Proofs.Discv5OnFindNodeARM64Gates

namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

def itemsNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 51 else 27

def itemsState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (itemsNext pos endAt))

def itemsTrace (base : Address) := [mark base 25,mark base 26]

theorem items_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) (count : s.readReg64 (.gpr 20) = pos)
    (bound : s.readReg64 (.gpr 21) = endAt) :
    Replay initial.pc (continuation initial) s (itemsTrace initial.pc) (itemsState initial.pc pos endAt s) ∧
      Cursor initial (itemsNext pos endAt) (itemsState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 26)
  have effect : (program initial.pc).evalInst instructions[25]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 20)) (s.readReg64 (.gpr 21) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 25 26 _ rfl]
  have cmp := retire_at (current := s) entry 25 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(25 : Site).val]! = mark initial.pc 25 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[26]! t = itemsState initial.pc pos endAt s := by
    change (if (compareFlags pos endAt).c then t.setPC (sitePC initial.pc 26 + (100))
      else t.setPC (sitePC initial.pc 26 + 4#64)) = _
    rw [compare_carry,site_edge _ 26 51 _ rfl,site_edge _ 26 27 _ rfl]
    change (if decide (endAt.toNat ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold itemsState itemsNext
    split <;> rfl
  have branch := retire_at (current := t) entry 26 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

def distanceRoomNext (pos : Address) : Site :=
  if decide (16 ≤ pos.toNat) then 25 else 38

def distanceRoomState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 16)).setPC (sitePC base (distanceRoomNext pos))

def distanceRoomTrace (base : Address) := [mark base 36,mark base 37]

theorem distanceRoom_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 36 s) (count : s.readReg64 (.gpr 22) = pos) :
    Replay initial.pc (continuation initial) s (distanceRoomTrace initial.pc) (distanceRoomState initial.pc pos s) ∧
      Cursor initial (distanceRoomNext pos) (distanceRoomState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 16)).setPC (sitePC initial.pc 37)
  have effect : (program initial.pc).evalInst instructions[36]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 22)) 16)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 36 37 _ rfl]
  have cmp := retire_at (current := s) entry 36 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(36 : Site).val]! = mark initial.pc 36 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[37]! t = distanceRoomState initial.pc pos s := by
    change (if (compareFlags pos 16).c then t.setPC (sitePC initial.pc 37 + (-48))
      else t.setPC (sitePC initial.pc 37 + 4#64)) = _
    rw [compare_carry,site_edge _ 37 25 _ rfl,site_edge _ 37 38 _ rfl]
    change (if decide (16 ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold distanceRoomState distanceRoomNext
    split <;> rfl
  have branch := retire_at (current := t) entry 37 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

def duplicateEndNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 48 else 43

def duplicateEndState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (duplicateEndNext pos endAt))

def duplicateEndTrace (base : Address) := [mark base 41,mark base 42]

theorem duplicateEnd_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) (count : s.readReg64 (.gpr 11) = pos)
    (bound : s.readReg64 (.gpr 22) = endAt) :
    Replay initial.pc (continuation initial) s (duplicateEndTrace initial.pc) (duplicateEndState initial.pc pos endAt s) ∧
      Cursor initial (duplicateEndNext pos endAt) (duplicateEndState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 42)
  have effect : (program initial.pc).evalInst instructions[41]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 11)) (s.readReg64 (.gpr 22) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 41 42 _ rfl]
  have cmp := retire_at (current := s) entry 41 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(41 : Site).val]! = mark initial.pc 41 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[42]! t = duplicateEndState initial.pc pos endAt s := by
    change (if (compareFlags pos endAt).c then t.setPC (sitePC initial.pc 42 + (24))
      else t.setPC (sitePC initial.pc 42 + 4#64)) = _
    rw [compare_carry,site_edge _ 42 48 _ rfl,site_edge _ 42 43 _ rfl]
    change (if decide (endAt.toNat ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold duplicateEndState duplicateEndNext
    split <;> rfl
  have branch := retire_at (current := t) entry 42 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

def resultsNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 91 else 55

def resultsState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (resultsNext pos endAt))

def resultsTrace (base : Address) := [mark base 53,mark base 54]

theorem results_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 53 s) (count : s.readReg64 (.gpr 27) = pos)
    (bound : s.readReg64 (.gpr 22) = endAt) :
    Replay initial.pc (continuation initial) s (resultsTrace initial.pc) (resultsState initial.pc pos endAt s) ∧
      Cursor initial (resultsNext pos endAt) (resultsState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 54)
  have effect : (program initial.pc).evalInst instructions[53]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 27)) (s.readReg64 (.gpr 22) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 53 54 _ rfl]
  have cmp := retire_at (current := s) entry 53 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(53 : Site).val]! = mark initial.pc 53 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[54]! t = resultsState initial.pc pos endAt s := by
    change (if (compareFlags pos endAt).c then t.setPC (sitePC initial.pc 54 + (148))
      else t.setPC (sitePC initial.pc 54 + 4#64)) = _
    rw [compare_carry,site_edge _ 54 91 _ rfl,site_edge _ 54 55 _ rfl]
    change (if decide (endAt.toNat ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold resultsState resultsNext
    split <;> rfl
  have branch := retire_at (current := t) entry 54 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

def resultRoomNext (pos : Address) : Site :=
  if decide (16 ≤ pos.toNat) then 91 else 57

def resultRoomState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 16)).setPC (sitePC base (resultRoomNext pos))

def resultRoomTrace (base : Address) := [mark base 55,mark base 56]

theorem resultRoom_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 55 s) (count : s.readReg64 (.gpr 23) = pos) :
    Replay initial.pc (continuation initial) s (resultRoomTrace initial.pc) (resultRoomState initial.pc pos s) ∧
      Cursor initial (resultRoomNext pos) (resultRoomState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 16)).setPC (sitePC initial.pc 56)
  have effect : (program initial.pc).evalInst instructions[55]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 23)) 16)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 55 56 _ rfl]
  have cmp := retire_at (current := s) entry 55 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(55 : Site).val]! = mark initial.pc 55 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[56]! t = resultRoomState initial.pc pos s := by
    change (if (compareFlags pos 16).c then t.setPC (sitePC initial.pc 56 + (140))
      else t.setPC (sitePC initial.pc 56 + 4#64)) = _
    rw [compare_carry,site_edge _ 56 91 _ rfl,site_edge _ 56 57 _ rfl]
    change (if decide (16 ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold resultRoomState resultRoomNext
    split <;> rfl
  have branch := retire_at (current := t) entry 56 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

def slotRoomNext (pos : Address) : Site :=
  if decide (16 ≤ pos.toNat) then 53 else 72

def slotRoomState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 16)).setPC (sitePC base (slotRoomNext pos))

def slotRoomTrace (base : Address) := [mark base 70,mark base 71]

theorem slotRoom_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 70 s) (count : s.readReg64 (.gpr 23) = pos) :
    Replay initial.pc (continuation initial) s (slotRoomTrace initial.pc) (slotRoomState initial.pc pos s) ∧
      Cursor initial (slotRoomNext pos) (slotRoomState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 16)).setPC (sitePC initial.pc 71)
  have effect : (program initial.pc).evalInst instructions[70]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 23)) 16)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 70 71 _ rfl]
  have cmp := retire_at (current := s) entry 70 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(70 : Site).val]! = mark initial.pc 70 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[71]! t = slotRoomState initial.pc pos s := by
    change (if (compareFlags pos 16).c then t.setPC (sitePC initial.pc 71 + (-72))
      else t.setPC (sitePC initial.pc 71 + 4#64)) = _
    rw [compare_carry,site_edge _ 71 53 _ rfl,site_edge _ 71 72 _ rfl]
    change (if decide (16 ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold slotRoomState slotRoomNext
    split <;> rfl
  have branch := retire_at (current := t) entry 71 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.OnFindNode.ARM64
