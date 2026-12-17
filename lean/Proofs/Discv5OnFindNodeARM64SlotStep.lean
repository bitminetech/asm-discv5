import Proofs.Discv5OnFindNodeARM64Member

namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem sub_exact (a b : Address) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

def memberTarget (n : Address) : Site := if n = 1#64 then 90 else 70

def stepTrace (base : Address) := [mark base 87,mark base 88,mark base 89]

def memberDec (base n : Address) (t : State) :=
  ((t.writeReg64 (.gpr 26) (n-1#64)).setPState
    (AddWithCarry64 n (~~~1#64) true).2).setPC (sitePC base 89)

def stepped (base n : Address) (s : State) :=
  let t := update s 25 (s.readReg64 (.gpr 25)+448) (sitePC base 88)
  (memberDec base n t).setPC (sitePC base (memberTarget n))

theorem step_run {initial s : State} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 87 s) (count : s.readReg64 (.gpr 26) = n) :
    Replay initial.pc (continuation initial) s (stepTrace initial.pc) (stepped initial.pc n s) ∧
      Cursor initial (memberTarget n) (stepped initial.pc n s) := by
  let t := update s 25 (s.readReg64 (.gpr 25)+448) (sitePC initial.pc 88)
  let u := memberDec initial.pc n t
  obtain ⟨a,ct⟩ := cur.reg (j := 88) entry 25 (s.readReg64 (.gpr 25)+448)
    (add_imm initial.pc s (.gpr 25) (.gpr 25) 448) rfl rfl
  have effect : (program initial.pc).evalInst instructions[88]! t = u := by
    change ((t.writeReg64 (.gpr 26) (AddWithCarry64 (s.readReg64 (.gpr 26)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 26)) (~~~1#64) true).2).advancePC = _
    rw [count,sub_exact]
    change ((t.writeReg64 (.gpr 26) (n-1#64)).setPState _).setPC (sitePC initial.pc 88+4#64) = _
    rw [site_edge _ 88 89 _ rfl]
    rfl
  have b := retire_at (current := t) entry 88 cur.image cur.live rfl effect
  have jump : (program initial.pc).evalInst instructions[89]! u = stepped initial.pc n s := by
    have z : u.pstate.z = (n - 1#64 == 0#64) := by
      change ((AddWithCarry64 n (~~~1#64) true).1 == 0#64) = _
      rw [sub_exact]
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 89 + (-76)) else
      u.setPC (sitePC initial.pc 89 + 4#64)) = u.setPC (sitePC initial.pc (memberTarget n))
    rw [z,site_edge _ 89 70 _ rfl,site_edge _ 89 90 _ rfl,memberTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl]
    · have diff : n - 1#64 ≠ 0#64 := by
        intro eq
        apply h
        simpa [eq] using (BitVec.sub_add_cancel n 1#64).symm
      rw [if_pos (by simp [diff]),if_neg h]
  have d := retire_at (current := u) entry 89 cur.image cur.live rfl jump
  exact ⟨a.append (b.append d),rfl,cur.live,cur.image⟩

end Discv5.OnFindNode.ARM64
