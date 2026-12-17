import Proofs.Discv5CloserARM64
import Proofs.Discv5LookupAdvanceARM64Index

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

def countNext (pos bound : Address) : Site :=
  if decide (bound.toNat ≤ pos.toNat) then 33 else 25

def countTrace (base q : Address) : List Access :=
  [⟨sitePC base 22,some (q+48,8),none⟩,mark base 23,mark base 24]

def countState (base pos bound : Address) (s : State) :=
  ((s.writeReg64 (.gpr 9) bound).setPState (compareFlags pos bound)).setPC (sitePC base (countNext pos bound))

theorem count_run {initial s : State} {q pos bound : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s) (arg : s.readReg64 (.gpr 19) = q)
    (index : s.readReg64 (.gpr 21) = pos)
    (grant : s.mem.canRead (q+48) 8 = true) (value : s.mem.read64 (q+48) = bound) :
    Replay initial.pc (continuation initial) s (countTrace initial.pc q) (countState initial.pc pos bound s) ∧
      Cursor initial (countNext pos bound) (countState initial.pc pos bound s) := by
  let t := update s 9 bound (sitePC initial.pc 23)
  obtain ⟨load,ct⟩ := cur.load (j := 23) entry 9 19 48 (q+48) bound (by decide)
    (by rw [arg]) value rfl rfl grant
  let u := (t.setPState (compareFlags pos bound)).setPC (sitePC initial.pc 24)
  have effect : (program initial.pc).evalInst instructions[23]! t = u := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) t = _
    rw [Discv5.Action.ARM64.compare_gpr,show t.readReg64 (.gpr 21) = pos from index,
      show t.readReg64 (.gpr 9) = bound from rfl]
    change (t.setPState _).setPC (sitePC initial.pc 23 + 4#64) = _
    rw [site_edge _ 23 24 _ rfl]
  have cmp := retire_at (current := t) entry 23 ct.image ct.live ct.pc effect
  have jump : (program initial.pc).evalInst instructions[24]! u = countState initial.pc pos bound s := by
    change (if (compareFlags pos bound).c then u.setPC (sitePC initial.pc 24 + 36)
      else u.setPC (sitePC initial.pc 24 + 4#64)) = _
    rw [compare_carry,site_edge _ 24 33 _ rfl,site_edge _ 24 25 _ rfl]
    unfold countState countNext
    split <;> rfl
  have branch := retire_at (current := u) entry 24 ct.image ct.live rfl jump
  exact ⟨load.append (cmp.append branch),rfl,ct.live,ct.image⟩

def askNext (pos bound : Address) : Site :=
  if decide (bound.toNat ≤ pos.toNat) then 64 else 38

def askTrace (base q : Address) : List Access :=
  [⟨sitePC base 35,some (q+48,8),none⟩,mark base 36,mark base 37]

def askState (base pos bound : Address) (s : State) :=
  ((s.writeReg64 (.gpr 9) bound).setPState (compareFlags pos bound)).setPC (sitePC base (askNext pos bound))

theorem ask_run {initial s : State} {q pos bound : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s) (arg : s.readReg64 (.gpr 19) = q)
    (index : s.readReg64 (.gpr 21) = pos)
    (grant : s.mem.canRead (q+48) 8 = true) (value : s.mem.read64 (q+48) = bound) :
    Replay initial.pc (continuation initial) s (askTrace initial.pc q) (askState initial.pc pos bound s) ∧
      Cursor initial (askNext pos bound) (askState initial.pc pos bound s) := by
  let t := update s 9 bound (sitePC initial.pc 36)
  obtain ⟨load,ct⟩ := cur.load (j := 36) entry 9 19 48 (q+48) bound (by decide)
    (by rw [arg]) value rfl rfl grant
  let u := (t.setPState (compareFlags pos bound)).setPC (sitePC initial.pc 37)
  have effect : (program initial.pc).evalInst instructions[36]! t = u := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) t = _
    rw [Discv5.Action.ARM64.compare_gpr,show t.readReg64 (.gpr 21) = pos from index,
      show t.readReg64 (.gpr 9) = bound from rfl]
    change (t.setPState _).setPC (sitePC initial.pc 36 + 4#64) = _
    rw [site_edge _ 36 37 _ rfl]
  have cmp := retire_at (current := t) entry 36 ct.image ct.live ct.pc effect
  have jump : (program initial.pc).evalInst instructions[37]! u = askState initial.pc pos bound s := by
    change (if (compareFlags pos bound).c then u.setPC (sitePC initial.pc 37 + 108)
      else u.setPC (sitePC initial.pc 37 + 4#64)) = _
    rw [compare_carry,site_edge _ 37 64 _ rfl,site_edge _ 37 38 _ rfl]
    unfold askState askNext
    split <;> rfl
  have branch := retire_at (current := u) entry 37 ct.image ct.live rfl jump
  exact ⟨load.append (cmp.append branch),rfl,ct.live,ct.image⟩

end Discv5.LookupAdvance.ARM64
