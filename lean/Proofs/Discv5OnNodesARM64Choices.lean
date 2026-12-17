import Proofs.Discv5OnNodesARM64Checks
namespace Discv5.OnNodes.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def knownTotalTarget (answer : BitVec 8) : Site := if !(answer == 0#8) then 98 else 91
def knownTotalTrace (base : Address) := [mark base 90]
def knownTotalState (base : Address) (answer : BitVec 8) (s : State) :=
  s.setPC (sitePC base (knownTotalTarget answer))

theorem knownTotal_run {initial s : State} {answer : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 90 s) (arg : s.readReg64 (.gpr 9) = answer.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (knownTotalTrace initial.pc) (knownTotalState initial.pc answer s) ∧
      Cursor initial (knownTotalTarget answer) (knownTotalState initial.pc answer s) := by
  let t := s
  have test : ((s.readReg .W32 (.gpr 9) == 0#64) != true) = (!(answer == 0#8)) := by
    change (((((s.readReg64 (.gpr 9)).truncate 32).zeroExtend 64) == 0#64) != true) = _
    rw [arg]
    exact (by decide +kernel : ∀ v : BitVec 8, ((((v.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) != true) = (!(v == 0#8))) answer
  have jump : (program initial.pc).evalInst instructions[90]! t = (knownTotalState initial.pc answer s) := by
    change (if (s.readReg .W32 (.gpr 9) == 0#64) != true then t.setPC (s.pc + 32)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (knownTotalTarget answer))
    rw [test,cur.pc,site_edge _ 90 98 _ rfl,site_edge _ 90 91 _ rfl,knownTotalTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 90 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def raised (v : BitVec 8) : Address := v.zeroExtend 64 + 1

theorem raised_nat (v : BitVec 8) : (raised v).toNat = v.toNat + 1 := by
  have := v.isLt
  rw [raised,BitVec.toNat_add,BitVec.zeroExtend,BitVec.toNat_setWidth]
  change (v.toNat % 2^64 + 1) % 2^64 = _
  omega

theorem raised_byte (v : BitVec 8) :
    (raised v).truncate 8 = BitVec.ofNat 8 (v.toNat+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate,BitVec.toNat_setWidth,raised_nat,BitVec.toNat_ofNat]

def increment (base : Address) (v : BitVec 8) (s : State) :=
  update s 10 (raised v) (sitePC base 100)

private theorem increment_value : ∀ v : BitVec 8,
    ((((AddWithCarry32 ((((v.zeroExtend 64).setWidth 32).setWidth 64).setWidth 32) 1 false).1.zeroExtend 64).truncate 32).zeroExtend 64) =
      raised v := by
  decide +kernel

theorem increment_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 99 s) (arg : s.readReg64 (.gpr 10) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s [mark initial.pc 99] (increment initial.pc v s) ∧
      Cursor initial 100 (increment initial.pc v s) := by
  refine cur.reg (j := 100) entry 10 (raised v) ?_ rfl rfl
  change execInstWithSvc noSyscalls (.addSubImm .W32 .ADD (.gpr 10) (.gpr 10) 1 false) s = _
  simp only [execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg32,State.writeReg]
  rw [arg]
  exact congrArg (fun y => (s.writeReg64 (.gpr 10) y).advancePC) (increment_value v)

theorem index_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 58 s) :
    let t := update s 20 (s.readReg64 (.gpr 20) >>> 5) (sitePC initial.pc 59)
    Replay initial.pc (continuation initial) s [mark initial.pc 58] t ∧ Cursor initial 59 t := by
  exact cur.reg (j := 59) entry 20 (s.readReg64 (.gpr 20) >>> 5) rfl rfl rfl

theorem getChild_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s) :
    let t := update s 24 (s.readReg64 (.gpr 22) + (s.readReg64 (.gpr 20) <<< 5)) (sitePC initial.pc 65)
    Replay initial.pc (continuation initial) s [mark initial.pc 64] t ∧ Cursor initial 65 t := by
  refine cur.reg (j := 65) entry 24 _ ?_ rfl rfl
  change (s.writeReg64 (.gpr 24) (evalAddSub .W64 .ADD (s.readReg64 (.gpr 22))
    (s.readReg64 (.gpr 20) <<< (5 : Nat)) none).1).advancePC = _
  rw [Discv5.Model.Closer.ARM64.add_exact]

def retainChoice (a : Address) (s : State) :=
  if !decide (a = 0#64) then (s.readReg64 (.gpr 23)) else 0#64

def retainState (base a : Address) (s : State) :=
  let t := (s.setPState (compareFlags a 0)).setPC (sitePC base 52)
  update t 23 (retainChoice a s) (sitePC base 53)

theorem retain_run {initial s : State} {a : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 51 s) (left : s.readReg64 (.gpr 9) = a) :
    Replay initial.pc (continuation initial) s [mark initial.pc 51,mark initial.pc 52] (retainState initial.pc a s) ∧
      Cursor initial 53 (retainState initial.pc a s) := by
  let t := (s.setPState (compareFlags a 0)).setPC (sitePC initial.pc 52)
  have cmp : (program initial.pc).evalInst instructions[51]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 0)).setPC (s.pc + 4#64) = _
    rw [left,cur.pc,site_edge _ 51 52 _ rfl]
  have first := retire_at (current := s) entry 51 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have ct : Cursor initial 52 t := ⟨rfl,cur.live,cur.image⟩
  have op : (program initial.pc).evalInst instructions[52]! t =
      (t.writeReg64 (.gpr 23) (retainChoice a s)).advancePC := by
    change (t.writeReg64 (.gpr 23) (if !(compareFlags a 0).z then (s.readReg64 (.gpr 23)) else 0#64)).advancePC = _
    rw [compare_zero]
    rfl
  obtain ⟨second,after⟩ := ct.reg (j := 53) entry 23 (retainChoice a s) op rfl rfl
  exact ⟨first.append second,after⟩

def capChoice (a b : Address) (s : State) :=
  if decide (a.toNat < b.toNat) then (s.readReg64 (.gpr 25)) else (s.readReg64 (.gpr 9))

def capState (base a b : Address) (s : State) :=
  let t := (s.setPState (compareFlags a b)).setPC (sitePC base 93)
  update t 9 (capChoice a b s) (sitePC base 94)

theorem cap_run {initial s : State} {a b : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 92 s) (left : s.readReg64 (.gpr 25) = a) (right : s.readReg64 (.gpr 9) = b) :
    Replay initial.pc (continuation initial) s [mark initial.pc 92,mark initial.pc 93] (capState initial.pc a b s) ∧
      Cursor initial 94 (capState initial.pc a b s) := by
  let t := (s.setPState (compareFlags a b)).setPC (sitePC initial.pc 93)
  have cmp : (program initial.pc).evalInst instructions[92]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [left,right,BitVec.shiftLeft_zero,cur.pc,site_edge _ 92 93 _ rfl]
  have first := retire_at (current := s) entry 92 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have ct : Cursor initial 93 t := ⟨rfl,cur.live,cur.image⟩
  have op : (program initial.pc).evalInst instructions[93]! t =
      (t.writeReg64 (.gpr 9) (capChoice a b s)).advancePC := by
    change (t.writeReg64 (.gpr 9) (if !(compareFlags a b).c then (s.readReg64 (.gpr 25)) else (s.readReg64 (.gpr 9)))).advancePC = _
    have test : (!(compareFlags a b).c) = decide (a.toNat < b.toNat) := by
      rw [compare_carry]
      apply Bool.eq_iff_iff.mpr
      simp
    rw [test]
    rfl
  obtain ⟨second,after⟩ := ct.reg (j := 94) entry 9 (capChoice a b s) op rfl rfl
  exact ⟨first.append second,after⟩

def floorOneChoice (a : Address) (s : State) :=
  if !decide (a = 0#64) then (s.readReg64 (.gpr 9)) else (s.readReg64 (.gpr 10))

def floorOneState (base a : Address) (s : State) :=
  let t := (s.setPState (compareFlags a 0)).setPC (sitePC base 96)
  update t 9 (floorOneChoice a s) (sitePC base 97)

theorem floorOne_run {initial s : State} {a : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 95 s) (left : s.readReg64 (.gpr 9) = a) :
    Replay initial.pc (continuation initial) s [mark initial.pc 95,mark initial.pc 96] (floorOneState initial.pc a s) ∧
      Cursor initial 97 (floorOneState initial.pc a s) := by
  let t := (s.setPState (compareFlags a 0)).setPC (sitePC initial.pc 96)
  have cmp : (program initial.pc).evalInst instructions[95]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 0)).setPC (s.pc + 4#64) = _
    rw [left,cur.pc,site_edge _ 95 96 _ rfl]
  have first := retire_at (current := s) entry 95 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have ct : Cursor initial 96 t := ⟨rfl,cur.live,cur.image⟩
  have op : (program initial.pc).evalInst instructions[96]! t =
      (t.writeReg64 (.gpr 9) (floorOneChoice a s)).advancePC := by
    change (t.writeReg64 (.gpr 9) (if !(compareFlags a 0).z then (s.readReg64 (.gpr 9)) else (s.readReg64 (.gpr 10)))).advancePC = _
    rw [compare_zero]
    rfl
  obtain ⟨second,after⟩ := ct.reg (j := 97) entry 9 (floorOneChoice a s) op rfl rfl
  exact ⟨first.append second,after⟩

private def cmp32 (a b : BitVec 32) : PState := (AddWithCarry32 a (~~~b) true).2

private theorem carry32 (a b : BitVec 32) : (cmp32 a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#33 + ((~~~b).setWidth 33 + a.setWidth 33)
  have sumNat : sum.toNat = 2^32 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

def needMoreNext (a b : Address) : Site := if a.toNat < b.toNat then 108 else 103

def needMoreState (base a b : Address) (s : State) :=
  (s.setPState (cmp32 (a.setWidth 32) (b.setWidth 32))).setPC (sitePC base (needMoreNext a b))

theorem needMore_run {initial s : State} {a b : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 101 s) (left : s.readReg64 (.gpr 10) = a) (right : s.readReg64 (.gpr 9) = b)
    (a32 : a.toNat < 2^32) (b32 : b.toNat < 2^32) :
    Replay initial.pc (continuation initial) s [mark initial.pc 101,mark initial.pc 102]
      (needMoreState initial.pc a b s) ∧ Cursor initial (needMoreNext a b) (needMoreState initial.pc a b s) := by
  let flags := cmp32 (a.setWidth 32) (b.setWidth 32)
  let t := (s.setPState flags).setPC (sitePC initial.pc 102)
  have cmp : (program initial.pc).evalInst instructions[101]! s = t := by
    change (s.setPState (cmp32 ((s.readReg .W32 (.gpr 10)).truncate 32)
      ((shiftVal .W32 (s.readReg .W32 (.gpr 9)) .LSL 0).truncate 32))).setPC (s.pc + 4#64) = _
    rw [cur.pc,site_edge _ 101 102 _ rfl]
    simp [t,flags,State.readReg,State.readReg32,shiftVal,shift32,
      BitVec.truncate,BitVec.zeroExtend]
    change (s.setPState (cmp32 ((s.readReg64 (.gpr 10)).setWidth 32) ((s.readReg64 (.gpr 9)).setWidth 32))).setPC _ = _
    rw [left,right]
  have first := retire_at (current := s) entry 101 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have jump : (program initial.pc).evalInst instructions[102]! t = needMoreState initial.pc a b s := by
    change (if !flags.c then t.setPC (sitePC initial.pc 102 + 24)
      else t.setPC (sitePC initial.pc 102 + 4#64)) = _
    have cond : (!flags.c) = decide (a.toNat < b.toNat) := by
      apply Bool.eq_iff_iff.mpr
      simp [flags,carry32,BitVec.toNat_setWidth,Nat.mod_eq_of_lt a32,Nat.mod_eq_of_lt b32]
    rw [cond,site_edge _ 102 108 _ rfl,site_edge _ 102 103 _ rfl]
    unfold needMoreState needMoreNext
    by_cases h : a.toNat < b.toNat <;> simp [h,t,flags] <;> rfl
  have branch := retire_at (current := t) entry 102 cur.image cur.live rfl jump
  exact ⟨first.append branch,rfl,cur.live,cur.image⟩

end Discv5.OnNodes.ARM64
