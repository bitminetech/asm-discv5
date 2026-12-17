import Proofs.Discv5RequestStartARM64Table

namespace Discv5.RequestStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def loopTarget (n : Address) : Site := if n = 1#64 then 24 else 19

def advanceTrace (base : Address) := [mark base 21,mark base 22,mark base 23]

theorem sub_exact (a b : Address) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

def decreased (base n : Address) (t : State) :=
  ((t.writeReg64 (.gpr 24) (n-1#64)).setPState
    (AddWithCarry64 n (~~~1#64) true).2).setPC (sitePC base 23)

def advanced (base n : Address) (s : State) :=
  let t := update s 23 (s.readReg64 (.gpr 23)+152) (sitePC base 22)
  (decreased base n t).setPC (sitePC base (loopTarget n))

theorem advance_run {initial s : State} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s) (count : s.readReg64 (.gpr 24) = n) :
    Replay initial.pc (continuation initial) s (advanceTrace initial.pc) (advanced initial.pc n s) ∧
      Cursor initial (loopTarget n) (advanced initial.pc n s) := by
  let t := update s 23 (s.readReg64 (.gpr 23)+152) (sitePC initial.pc 22)
  let u := decreased initial.pc n t
  obtain ⟨a,ct⟩ := cur.reg (j := 22) entry 23 (s.readReg64 (.gpr 23)+152)
    (add_imm initial.pc s (.gpr 23) (.gpr 23) 152) rfl rfl
  have effect : (program initial.pc).evalInst instructions[22]! t = u := by
    change ((t.writeReg64 (.gpr 24) (AddWithCarry64 (s.readReg64 (.gpr 24)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 24)) (~~~1#64) true).2).advancePC = _
    rw [count,sub_exact]
    change ((t.writeReg64 (.gpr 24) (n-1#64)).setPState _).setPC (sitePC initial.pc 22+4#64) = _
    rw [site_edge _ 22 23 _ rfl]
    rfl
  have b := retire_at (current := t) entry 22 cur.image cur.live rfl effect
  have jump : (program initial.pc).evalInst instructions[23]! u = advanced initial.pc n s := by
    have z : u.pstate.z = (n - 1#64 == 0#64) := by
      change ((AddWithCarry64 n (~~~1#64) true).1 == 0#64) = _
      rw [sub_exact]
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 23 + (-16)) else
      u.setPC (sitePC initial.pc 23 + 4#64)) = u.setPC (sitePC initial.pc (loopTarget n))
    rw [z,site_edge _ 23 19 _ rfl,site_edge _ 23 24 _ rfl,loopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl]
    · have diff : n - 1#64 ≠ 0#64 := by
        intro eq
        apply h
        simpa [eq] using (BitVec.sub_add_cancel n 1#64).symm
      rw [if_pos (by simp [diff]),if_neg h]
  have d := retire_at (current := u) entry 23 cur.image cur.live rfl jump
  exact ⟨a.append (b.append d),rfl,cur.live,cur.image⟩

end Discv5.RequestStart.ARM64
