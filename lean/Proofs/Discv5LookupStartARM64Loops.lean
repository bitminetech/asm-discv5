import Proofs.Discv5LookupStartARM64Table

namespace Discv5.LookupStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def loopTarget (n : Address) : Site := if n = 1#64 then 21 else 16

def advanceTrace (base : Address) := [mark base 18,mark base 19,mark base 20]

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
  ((t.writeReg64 (.gpr 21) (n-1#64)).setPState
    (AddWithCarry64 n (~~~1#64) true).2).setPC (sitePC base 20)

def advanced (base n : Address) (s : State) :=
  let t := update s 20 (s.readReg64 (.gpr 20)+1848) (sitePC base 19)
  (decreased base n t).setPC (sitePC base (loopTarget n))

theorem advance_run {initial s : State} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 18 s) (count : s.readReg64 (.gpr 21) = n) :
    Replay initial.pc (continuation initial) s (advanceTrace initial.pc) (advanced initial.pc n s) ∧
      Cursor initial (loopTarget n) (advanced initial.pc n s) := by
  let t := update s 20 (s.readReg64 (.gpr 20)+1848) (sitePC initial.pc 19)
  let u := decreased initial.pc n t
  obtain ⟨a,ct⟩ := cur.reg (j := 19) entry 20 (s.readReg64 (.gpr 20)+1848)
    (add_imm initial.pc s (.gpr 20) (.gpr 20) 1848) rfl rfl
  have effect : (program initial.pc).evalInst instructions[19]! t = u := by
    change ((t.writeReg64 (.gpr 21) (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).2).advancePC = _
    rw [count,sub_exact]
    change ((t.writeReg64 (.gpr 21) (n-1#64)).setPState _).setPC (sitePC initial.pc 19+4#64) = _
    rw [site_edge _ 19 20 _ rfl]
    rfl
  have b := retire_at (current := t) entry 19 cur.image cur.live rfl effect
  have jump : (program initial.pc).evalInst instructions[20]! u = advanced initial.pc n s := by
    have z : u.pstate.z = (n - 1#64 == 0#64) := by
      change ((AddWithCarry64 n (~~~1#64) true).1 == 0#64) = _
      rw [sub_exact]
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 20 + (-16)) else
      u.setPC (sitePC initial.pc 20 + 4#64)) = u.setPC (sitePC initial.pc (loopTarget n))
    rw [z,site_edge _ 20 16 _ rfl,site_edge _ 20 21 _ rfl,loopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl]
    · have diff : n - 1#64 ≠ 0#64 := by
        intro eq
        apply h
        simpa [eq] using (BitVec.sub_add_cancel n 1#64).symm
      rw [if_pos (by simp [diff]),if_neg h]
  have d := retire_at (current := u) entry 20 cur.image cur.live rfl jump
  exact ⟨a.append (b.append d),rfl,cur.live,cur.image⟩

def memberTarget (n : Address) : Site := if n = 1#64 then 48 else 38

def stepTrace (base : Address) := [mark base 45,mark base 46,mark base 47]

def memberDec (base n : Address) (t : State) :=
  ((t.writeReg64 (.gpr 23) (n-1#64)).setPState
    (AddWithCarry64 n (~~~1#64) true).2).setPC (sitePC base 47)

def stepped (base n : Address) (s : State) :=
  let t := update s 22 (s.readReg64 (.gpr 22)+448) (sitePC base 46)
  (memberDec base n t).setPC (sitePC base (memberTarget n))

theorem step_run {initial s : State} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 45 s) (count : s.readReg64 (.gpr 23) = n) :
    Replay initial.pc (continuation initial) s (stepTrace initial.pc) (stepped initial.pc n s) ∧
      Cursor initial (memberTarget n) (stepped initial.pc n s) := by
  let t := update s 22 (s.readReg64 (.gpr 22)+448) (sitePC initial.pc 46)
  let u := memberDec initial.pc n t
  obtain ⟨a,ct⟩ := cur.reg (j := 46) entry 22 (s.readReg64 (.gpr 22)+448)
    (add_imm initial.pc s (.gpr 22) (.gpr 22) 448) rfl rfl
  have effect : (program initial.pc).evalInst instructions[46]! t = u := by
    change ((t.writeReg64 (.gpr 23) (AddWithCarry64 (s.readReg64 (.gpr 23)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 23)) (~~~1#64) true).2).advancePC = _
    rw [count,sub_exact]
    change ((t.writeReg64 (.gpr 23) (n-1#64)).setPState _).setPC (sitePC initial.pc 46+4#64) = _
    rw [site_edge _ 46 47 _ rfl]
    rfl
  have b := retire_at (current := t) entry 46 cur.image cur.live rfl effect
  have jump : (program initial.pc).evalInst instructions[47]! u = stepped initial.pc n s := by
    have z : u.pstate.z = (n - 1#64 == 0#64) := by
      change ((AddWithCarry64 n (~~~1#64) true).1 == 0#64) = _
      rw [sub_exact]
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 47 + (-36)) else
      u.setPC (sitePC initial.pc 47 + 4#64)) = u.setPC (sitePC initial.pc (memberTarget n))
    rw [z,site_edge _ 47 38 _ rfl,site_edge _ 47 48 _ rfl,memberTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl]
    · have diff : n - 1#64 ≠ 0#64 := by
        intro eq
        apply h
        simpa [eq] using (BitVec.sub_add_cancel n 1#64).symm
      rw [if_pos (by simp [diff]),if_neg h]
  have d := retire_at (current := u) entry 47 cur.image cur.live rfl jump
  exact ⟨a.append (b.append d),rfl,cur.live,cur.image⟩

end Discv5.LookupStart.ARM64
