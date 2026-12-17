import Proofs.Discv5LookupAdvanceARM64Locate

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)

def increment (flag total : Address) := if flag = 1#64 then total+1 else total

def pendingTrace (base q : Address) : List Access :=
  [⟨sitePC base 28,some (q+104,8),none⟩,mark base 29,mark base 30]

def pendingState (base flag : Address) (s : State) :=
  let t := update s 10 flag (sitePC base 29)
  let u := (t.setPState (compareFlags flag 1)).setPC (sitePC base 30)
  update u 20 (increment flag (s.readReg64 (.gpr 20))) (sitePC base 31)

theorem pending_run {initial s : State} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 28 s) (arg : s.readReg64 (.gpr 22) = q)
    (grant : s.mem.canRead (q+104) 8 = true) (value : s.mem.read64 (q+104) = flag) :
    Replay initial.pc (continuation initial) s (pendingTrace initial.pc q) (pendingState initial.pc flag s) ∧
      Cursor initial 31 (pendingState initial.pc flag s) := by
  let t := update s 10 flag (sitePC initial.pc 29)
  obtain ⟨load,ct⟩ := cur.load (j := 29) entry 10 22 104 (q+104) flag (by decide)
    (by rw [arg]) value rfl rfl grant
  let u := (t.setPState (compareFlags flag 1)).setPC (sitePC initial.pc 30)
  have effect : (program initial.pc).evalInst instructions[29]! t = u := by
    change (t.setPState (compareFlags flag 1)).setPC (sitePC initial.pc 29 + 4#64) = _
    rw [site_edge _ 29 30 _ rfl]
  have cmp := retire_at (current := t) entry 29 ct.image ct.live ct.pc effect
  have cu : Cursor initial 30 u := ⟨rfl,ct.live,ct.image⟩
  have selectOp : (program initial.pc).evalInst instructions[30]! u =
      (u.writeReg64 (.gpr 20) (increment flag (s.readReg64 (.gpr 20)))).advancePC := by
    let x := s.readReg64 (.gpr 20)
    change (u.writeReg64 (.gpr 20) (if !(compareFlags flag 1).z then x else x + 1)).advancePC = _
    rw [compare_zero]
    by_cases hit : flag = 1#64 <;> simp [increment,hit,x]
  obtain ⟨finish,cf⟩ := cu.reg (j := 31) entry 20 _ selectOp rfl rfl
  exact ⟨load.append (cmp.append finish),cf⟩

def nonzeroNext (flag : Address) : Site := if !decide (flag = 0#64) then 62 else 44

def nonzeroTrace (base q : Address) : List Access :=
  [⟨sitePC base 41,some (q+104,8),none⟩,mark base 42,mark base 43]

def nonzeroState (base flag : Address) (s : State) :=
  let t := update s 10 flag (sitePC base 42)
  let u := (t.setPState (compareFlags flag 0)).setPC (sitePC base 43)
  u.setPC (sitePC base (nonzeroNext flag))

theorem nonzero_run {initial s : State} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) (arg : s.readReg64 (.gpr 22) = q)
    (grant : s.mem.canRead (q+104) 8 = true) (value : s.mem.read64 (q+104) = flag) :
    Replay initial.pc (continuation initial) s (nonzeroTrace initial.pc q) (nonzeroState initial.pc flag s) ∧
      Cursor initial (nonzeroNext flag) (nonzeroState initial.pc flag s) := by
  let t := update s 10 flag (sitePC initial.pc 42)
  obtain ⟨load,ct⟩ := cur.load (j := 42) entry 10 22 104 (q+104) flag (by decide)
    (by rw [arg]) value rfl rfl grant
  let u := (t.setPState (compareFlags flag 0)).setPC (sitePC initial.pc 43)
  have effect : (program initial.pc).evalInst instructions[42]! t = u := by
    change (t.setPState (compareFlags flag 0)).setPC (sitePC initial.pc 42 + 4#64) = _
    rw [site_edge _ 42 43 _ rfl]
  have cmp := retire_at (current := t) entry 42 ct.image ct.live ct.pc effect
  have jump : (program initial.pc).evalInst instructions[43]! u = nonzeroState initial.pc flag s := by
    change (if !(compareFlags flag 0#64).z then u.setPC (sitePC initial.pc 43 + 76)
      else u.setPC (sitePC initial.pc 43 + 4#64)) = _
    rw [compare_zero,site_edge _ 43 62 _ rfl,site_edge _ 43 44 _ rfl]
    dsimp only [nonzeroState,nonzeroNext]
    split <;> rfl
  have branch := retire_at (current := u) entry 43 ct.image ct.live rfl jump
  exact ⟨load.append (cmp.append branch),rfl,ct.live,ct.image⟩

end Discv5.LookupAdvance.ARM64
