import Proofs.Discv5TimersARM64Choices
namespace Discv5.Timers.ARM64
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

private theorem keep {s : State} {base : Address} {i : Site} (reg : BitVec 5) (before after : Address)
    (part : BitVec 16) (shift : Nat)
    (code : instructions[i.val]! = .moveWide .W64 .MOVK (.gpr reg) part shift)
    (atReg : s.readReg64 (.gpr reg) = before)
    (value : (before &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift) = after) :
    (program base).evalInst instructions[i.val]! s = (s.writeReg64 (.gpr reg) after).advancePC := by
  rw [code]
  change (s.writeReg64 (.gpr reg) ((s.readReg64 (.gpr reg) &&& (~~~(0xffff#64 <<< shift))) |||
    (part.zeroExtend 64 <<< shift))).advancePC = _
  rw [atReg,value]

def requestsState (base : Address) (s : State) :=
  let t11 := update s 9 36528 (sitePC base 11)
  let t12 := update t11 9 233136 (sitePC base 12)
  let t13 := update t12 9 233136 (sitePC base 13)
  let t14 := update t13 9 233136 (sitePC base 14)
  let t15 := update t14 20 (s.readReg64 (.gpr 19) + 233136) (sitePC base 15)
  let t16 := update t15 21 32 (sitePC base 16)
  t16

def requestsTrace (base : Address) := [mark base 10,mark base 11,mark base 12,mark base 13,mark base 14,mark base 15]

theorem requests_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 10 s) :
    Replay initial.pc (continuation initial) s (requestsTrace initial.pc) (requestsState initial.pc s) ∧
      Cursor initial 16 (requestsState initial.pc s) := by
  let t11 := update s 9 36528 (sitePC initial.pc 11)
  let t12 := update t11 9 233136 (sitePC initial.pc 12)
  let t13 := update t12 9 233136 (sitePC initial.pc 13)
  let t14 := update t13 9 233136 (sitePC initial.pc 14)
  let t15 := update t14 20 (s.readReg64 (.gpr 19) + 233136) (sitePC initial.pc 15)
  obtain ⟨r10,c11⟩ := cur.reg (j := 11) entry 9 36528
    rfl rfl rfl
  obtain ⟨r11,c12⟩ := c11.reg (j := 12) entry 9 233136
    (keep (i := 11) 9 36528 233136 3 16 rfl rfl rfl) rfl rfl
  obtain ⟨r12,c13⟩ := c12.reg (j := 13) entry 9 233136
    (keep (i := 12) 9 233136 233136 0 32 rfl rfl rfl) rfl rfl
  obtain ⟨r13,c14⟩ := c13.reg (j := 14) entry 9 233136
    (keep (i := 13) 9 233136 233136 0 48 rfl rfl rfl) rfl rfl
  obtain ⟨r14,c15⟩ := c14.reg (j := 15) entry 20 (s.readReg64 (.gpr 19) + 233136)
    (Discv5.Action.ARM64.add_gpr initial.pc t14 (.gpr 20) (.gpr 19) (.gpr 9)) rfl rfl
  obtain ⟨r15,c16⟩ := c15.reg (j := 16) entry 21 32
    rfl rfl rfl
  exact ⟨r10.append (r11.append (r12.append (r13.append (r14.append (r15))))),c16⟩

def nextRefreshState (base : Address) (s : State) :=
  let t72 := update s 10 30528 (sitePC base 72)
  let t73 := update t72 10 1800000 (sitePC base 73)
  let t74 := update t73 10 1800000 (sitePC base 74)
  let t75 := update t74 10 1800000 (sitePC base 75)
  let t76 := update t75 9 (s.readReg64 (.gpr 22) + 1800000) (sitePC base 76)
  t76

def nextRefreshTrace (base : Address) := [mark base 71,mark base 72,mark base 73,mark base 74,mark base 75]

theorem nextRefresh_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 71 s) :
    Replay initial.pc (continuation initial) s (nextRefreshTrace initial.pc) (nextRefreshState initial.pc s) ∧
      Cursor initial 76 (nextRefreshState initial.pc s) := by
  let t72 := update s 10 30528 (sitePC initial.pc 72)
  let t73 := update t72 10 1800000 (sitePC initial.pc 73)
  let t74 := update t73 10 1800000 (sitePC initial.pc 74)
  let t75 := update t74 10 1800000 (sitePC initial.pc 75)
  obtain ⟨r71,c72⟩ := cur.reg (j := 72) entry 10 30528
    rfl rfl rfl
  obtain ⟨r72,c73⟩ := c72.reg (j := 73) entry 10 1800000
    (keep (i := 72) 10 30528 1800000 27 16 rfl rfl rfl) rfl rfl
  obtain ⟨r73,c74⟩ := c73.reg (j := 74) entry 10 1800000
    (keep (i := 73) 10 1800000 1800000 0 32 rfl rfl rfl) rfl rfl
  obtain ⟨r74,c75⟩ := c74.reg (j := 75) entry 10 1800000
    (keep (i := 74) 10 1800000 1800000 0 48 rfl rfl rfl) rfl rfl
  obtain ⟨r75,c76⟩ := c75.reg (j := 76) entry 9 (s.readReg64 (.gpr 22) + 1800000)
    (Discv5.Action.ARM64.add_gpr initial.pc t75 (.gpr 9) (.gpr 22) (.gpr 10)) rfl rfl
  exact ⟨r71.append (r72.append (r73.append (r74.append (r75)))),c76⟩

def lookupsState (base : Address) (s : State) :=
  let t81 := update s 9 41392 (sitePC base 81)
  let t82 := update t81 9 238000 (sitePC base 82)
  let t83 := update t82 9 238000 (sitePC base 83)
  let t84 := update t83 9 238000 (sitePC base 84)
  let t85 := update t84 20 (s.readReg64 (.gpr 19) + 238000) (sitePC base 85)
  let t86 := update t85 21 4 (sitePC base 86)
  t86

def lookupsTrace (base : Address) := [mark base 80,mark base 81,mark base 82,mark base 83,mark base 84,mark base 85]

theorem lookups_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 80 s) :
    Replay initial.pc (continuation initial) s (lookupsTrace initial.pc) (lookupsState initial.pc s) ∧
      Cursor initial 86 (lookupsState initial.pc s) := by
  let t81 := update s 9 41392 (sitePC initial.pc 81)
  let t82 := update t81 9 238000 (sitePC initial.pc 82)
  let t83 := update t82 9 238000 (sitePC initial.pc 83)
  let t84 := update t83 9 238000 (sitePC initial.pc 84)
  let t85 := update t84 20 (s.readReg64 (.gpr 19) + 238000) (sitePC initial.pc 85)
  obtain ⟨r80,c81⟩ := cur.reg (j := 81) entry 9 41392
    rfl rfl rfl
  obtain ⟨r81,c82⟩ := c81.reg (j := 82) entry 9 238000
    (keep (i := 81) 9 41392 238000 3 16 rfl rfl rfl) rfl rfl
  obtain ⟨r82,c83⟩ := c82.reg (j := 83) entry 9 238000
    (keep (i := 82) 9 238000 238000 0 32 rfl rfl rfl) rfl rfl
  obtain ⟨r83,c84⟩ := c83.reg (j := 84) entry 9 238000
    (keep (i := 83) 9 238000 238000 0 48 rfl rfl rfl) rfl rfl
  obtain ⟨r84,c85⟩ := c84.reg (j := 85) entry 20 (s.readReg64 (.gpr 19) + 238000)
    (Discv5.Action.ARM64.add_gpr initial.pc t84 (.gpr 20) (.gpr 19) (.gpr 9)) rfl rfl
  obtain ⟨r85,c86⟩ := c85.reg (j := 86) entry 21 4
    rfl rfl rfl
  exact ⟨r80.append (r81.append (r82.append (r83.append (r84.append (r85))))),c86⟩

def requestLoopTarget (n : Address) : Site := if n = 1#64 then 30 else 16

def requestLoopTrace (base : Address) := [mark base 27,mark base 28,mark base 29]

def requestLoopDec (base n : Address) (t : State) :=
  ((t.writeReg64 (.gpr 21) (n-1#64)).setPState
    (AddWithCarry64 n (~~~1#64) true).2).setPC (sitePC base 29)

def requestLoopState (base n : Address) (s : State) :=
  let t := update s 20 (s.readReg64 (.gpr 20)+152) (sitePC base 28)
  (requestLoopDec base n t).setPC (sitePC base (requestLoopTarget n))

theorem requestLoop_run {initial s : State} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s) (count : s.readReg64 (.gpr 21) = n) :
    Replay initial.pc (continuation initial) s (requestLoopTrace initial.pc) (requestLoopState initial.pc n s) ∧
      Cursor initial (requestLoopTarget n) (requestLoopState initial.pc n s) := by
  let t := update s 20 (s.readReg64 (.gpr 20)+152) (sitePC initial.pc 28)
  let u := requestLoopDec initial.pc n t
  obtain ⟨a,ct⟩ := cur.reg (j := 28) entry 20 (s.readReg64 (.gpr 20)+152)
    (add_imm initial.pc s (.gpr 20) (.gpr 20) 152) rfl rfl
  have effect : (program initial.pc).evalInst instructions[28]! t = u := by
    change ((t.writeReg64 (.gpr 21) (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).2).advancePC = _
    rw [count,sub_exact]
    change ((t.writeReg64 (.gpr 21) (n-1#64)).setPState _).setPC (sitePC initial.pc 28+4#64) = _
    rw [site_edge _ 28 29 _ rfl]
    rfl
  have b := retire_at (current := t) entry 28 cur.image cur.live rfl effect
  have jump : (program initial.pc).evalInst instructions[29]! u = requestLoopState initial.pc n s := by
    have z : u.pstate.z = (n - 1#64 == 0#64) := by
      change ((AddWithCarry64 n (~~~1#64) true).1 == 0#64) = _
      rw [sub_exact]
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 29 + (-52)) else
      u.setPC (sitePC initial.pc 29 + 4#64)) = u.setPC (sitePC initial.pc (requestLoopTarget n))
    rw [z,site_edge _ 29 16 _ rfl,site_edge _ 29 30 _ rfl,requestLoopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl]
    · have diff : n - 1#64 ≠ 0#64 := by
        intro eq
        apply h
        simpa [eq] using (BitVec.sub_add_cancel n 1#64).symm
      rw [if_pos (by simp [diff]),if_neg h]
  have d := retire_at (current := u) entry 29 cur.image cur.live rfl jump
  exact ⟨a.append (b.append d),rfl,cur.live,cur.image⟩

def peerLoopTarget (n : Address) : Site := if n = 1#64 then 54 else 38

def peerLoopTrace (base : Address) := [mark base 51,mark base 52,mark base 53]

def peerLoopDec (base n : Address) (t : State) :=
  ((t.writeReg64 (.gpr 21) (n-1#64)).setPState
    (AddWithCarry64 n (~~~1#64) true).2).setPC (sitePC base 53)

def peerLoopState (base n : Address) (s : State) :=
  let t := update s 20 (s.readReg64 (.gpr 20)+448) (sitePC base 52)
  (peerLoopDec base n t).setPC (sitePC base (peerLoopTarget n))

theorem peerLoop_run {initial s : State} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 51 s) (count : s.readReg64 (.gpr 21) = n) :
    Replay initial.pc (continuation initial) s (peerLoopTrace initial.pc) (peerLoopState initial.pc n s) ∧
      Cursor initial (peerLoopTarget n) (peerLoopState initial.pc n s) := by
  let t := update s 20 (s.readReg64 (.gpr 20)+448) (sitePC initial.pc 52)
  let u := peerLoopDec initial.pc n t
  obtain ⟨a,ct⟩ := cur.reg (j := 52) entry 20 (s.readReg64 (.gpr 20)+448)
    (add_imm initial.pc s (.gpr 20) (.gpr 20) 448) rfl rfl
  have effect : (program initial.pc).evalInst instructions[52]! t = u := by
    change ((t.writeReg64 (.gpr 21) (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).2).advancePC = _
    rw [count,sub_exact]
    change ((t.writeReg64 (.gpr 21) (n-1#64)).setPState _).setPC (sitePC initial.pc 52+4#64) = _
    rw [site_edge _ 52 53 _ rfl]
    rfl
  have b := retire_at (current := t) entry 52 cur.image cur.live rfl effect
  have jump : (program initial.pc).evalInst instructions[53]! u = peerLoopState initial.pc n s := by
    have z : u.pstate.z = (n - 1#64 == 0#64) := by
      change ((AddWithCarry64 n (~~~1#64) true).1 == 0#64) = _
      rw [sub_exact]
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 53 + (-60)) else
      u.setPC (sitePC initial.pc 53 + 4#64)) = u.setPC (sitePC initial.pc (peerLoopTarget n))
    rw [z,site_edge _ 53 38 _ rfl,site_edge _ 53 54 _ rfl,peerLoopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl]
    · have diff : n - 1#64 ≠ 0#64 := by
        intro eq
        apply h
        simpa [eq] using (BitVec.sub_add_cancel n 1#64).symm
      rw [if_pos (by simp [diff]),if_neg h]
  have d := retire_at (current := u) entry 53 cur.image cur.live rfl jump
  exact ⟨a.append (b.append d),rfl,cur.live,cur.image⟩

def lookupLoopTarget (n : Address) : Site := if n = 1#64 then 92 else 86

def lookupLoopTrace (base : Address) := [mark base 89,mark base 90,mark base 91]

def lookupLoopDec (base n : Address) (t : State) :=
  ((t.writeReg64 (.gpr 21) (n-1#64)).setPState
    (AddWithCarry64 n (~~~1#64) true).2).setPC (sitePC base 91)

def lookupLoopState (base n : Address) (s : State) :=
  let t := update s 20 (s.readReg64 (.gpr 20)+1848) (sitePC base 90)
  (lookupLoopDec base n t).setPC (sitePC base (lookupLoopTarget n))

theorem lookupLoop_run {initial s : State} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 89 s) (count : s.readReg64 (.gpr 21) = n) :
    Replay initial.pc (continuation initial) s (lookupLoopTrace initial.pc) (lookupLoopState initial.pc n s) ∧
      Cursor initial (lookupLoopTarget n) (lookupLoopState initial.pc n s) := by
  let t := update s 20 (s.readReg64 (.gpr 20)+1848) (sitePC initial.pc 90)
  let u := lookupLoopDec initial.pc n t
  obtain ⟨a,ct⟩ := cur.reg (j := 90) entry 20 (s.readReg64 (.gpr 20)+1848)
    (add_imm initial.pc s (.gpr 20) (.gpr 20) 1848) rfl rfl
  have effect : (program initial.pc).evalInst instructions[90]! t = u := by
    change ((t.writeReg64 (.gpr 21) (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).2).advancePC = _
    rw [count,sub_exact]
    change ((t.writeReg64 (.gpr 21) (n-1#64)).setPState _).setPC (sitePC initial.pc 90+4#64) = _
    rw [site_edge _ 90 91 _ rfl]
    rfl
  have b := retire_at (current := t) entry 90 cur.image cur.live rfl effect
  have jump : (program initial.pc).evalInst instructions[91]! u = lookupLoopState initial.pc n s := by
    have z : u.pstate.z = (n - 1#64 == 0#64) := by
      change ((AddWithCarry64 n (~~~1#64) true).1 == 0#64) = _
      rw [sub_exact]
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 91 + (-20)) else
      u.setPC (sitePC initial.pc 91 + 4#64)) = u.setPC (sitePC initial.pc (lookupLoopTarget n))
    rw [z,site_edge _ 91 86 _ rfl,site_edge _ 91 92 _ rfl,lookupLoopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl]
    · have diff : n - 1#64 ≠ 0#64 := by
        intro eq
        apply h
        simpa [eq] using (BitVec.sub_add_cancel n 1#64).symm
      rw [if_pos (by simp [diff]),if_neg h]
  have d := retire_at (current := u) entry 91 cur.image cur.live rfl jump
  exact ⟨a.append (b.append d),rfl,cur.live,cur.image⟩

end Discv5.Timers.ARM64
