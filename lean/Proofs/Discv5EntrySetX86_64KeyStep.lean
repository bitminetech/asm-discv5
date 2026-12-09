import Proofs.Discv5EntrySetX86_64KeyBounds

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline
open Discv5.IPLAN.X86_64 (low32 sub_zf_d)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

private def extended (a : BitVec 8) : Address := a.zeroExtend 64

private theorem truncate_extended (a : BitVec 8) :
    (extended a).truncate 32 = a.zeroExtend 32 := by
  simp only [extended, BitVec.truncate, BitVec.zeroExtend]
  exact BitVec.setWidth_setWidth_of_le _ (by decide)

private theorem view_extended (a : BitVec 8) : Value.trunc .d (extended a) = extended a := by
  rw [low32, truncate_extended]
  unfold extended
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have small := a.isLt
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^32 by omega)]

theorem byte_below (a b : BitVec 8) (f : Flags) :
    Cc.b.eval (Flags.sub .d (extended a) (extended b) f) = decide (a < b) := by
  change decide ((Value.trunc .d (extended a)).toNat < (Value.trunc .d (extended b)).toNat) = _
  rw [view_extended, view_extended]
  have x : (extended a).toNat = a.toNat := by
    simp only [extended, BitVec.zeroExtend, BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have h := a.isLt
    omega
  have y : (extended b).toNat = b.toNat := by
    simp only [extended, BitVec.zeroExtend, BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have h := b.isLt
    omega
  rw [x,y]
  rfl

theorem byte_above (a b : BitVec 8) (f : Flags) :
    Cc.a.eval (Flags.sub .d (extended a) (extended b) f) = decide (b < a) := by
  change (!(Cc.b.eval (Flags.sub .d (extended a) (extended b) f)) &&
    !(Flags.sub .d (extended a) (extended b) f).zf) = _
  rw [byte_below, sub_zf_d, truncate_extended, truncate_extended]
  by_cases same : a = b
  · subst b
    simp
  · have resized : a.zeroExtend 32 ≠ b.zeroExtend 32 := by
      intro h
      have eq := congrArg (·.truncate 8) h
      apply same
      simpa only [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32),
        BitVec.setWidth_eq] using eq
    rw [beq_eq_false_iff_ne.mpr resized]
    by_cases less : a < b
    · have reversed : ¬b < a := by have h : a.toNat < b.toNat := less; exact Nat.not_lt_of_gt h
      simp [less,reversed]
    · have order : b < a := by
        have distinct : a.toNat ≠ b.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
        have le : ¬a.toNat < b.toNat := less
        change b.toNat < a.toNat
        omega
      simp [less,order]

def addrLeft (s : Cpu) : Address := s.regs.r10 + s.regs.rcx
def addrRight (s : Cpu) : Address := s.regs.rbp + s.regs.rcx
def leftByte (s : Cpu) := s.mem.read (addrLeft s)
def rightByte (s : Cpu) := s.mem.read (addrRight s)

def keyBytesAt (base : Address) (s : Cpu) : Cpu :=
  let a := movePC s .rax (extended (leftByte s)) (sitePC base 27)
  let b := movePC a .rdx (extended (rightByte s)) (sitePC base 28)
  (compared b base 29 .d .rax .rdx).setRip
    (sitePC base (if leftByte s < rightByte s then keyExit .lt else
      if rightByte s < leftByte s then keyExit .gt else 31))

def keyBytesEvents (base : Address) (s : Cpu) : List Event :=
  [.caller ⟨sitePC base 26,5,some (addrLeft s,1),none⟩,
   .caller ⟨sitePC base 27,5,some (addrRight s,1),none⟩,
   marked base 28, marked base 29] ++
    if leftByte s < rightByte s then [] else [marked base 30]

theorem compare_bytes {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 26 s) :
    Replay initial.rip (continuation initial) s (keyBytesEvents initial.rip s) (keyBytesAt initial.rip s) := by
  let base := initial.rip
  let a := movePC s .rax (extended (leftByte s)) (sitePC base 27)
  let b := movePC a .rdx (extended (rightByte s)) (sitePC base 28)
  let c := compared b base 29 .d .rax .rdx
  let left : Ea := {base := some .r10,index := some .rcx}
  let right : Ea := {base := some .rbp,index := some .rcx}
  have address₁ : left.addr s (s.rip + 5#64) = addrLeft s := by
    simp [left, Ea.addr, Ea.offset, Scale.toVal, addrLeft, Regs.get]
  have address₂ : right.addr a (a.rip + 5#64) = addrRight s := by
    simp [right, Ea.addr, Ea.offset, Scale.toVal, addrRight, a, movePC, Regs.get, Regs.set]
  have one := byte_read_at (j:=27) entry cursor .rax left (addrLeft s) 5 rfl rfl address₁ (by decide)
  have fromA : Cursor base 27 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have two := byte_read_at (j:=28) entry fromA .rdx right (addrRight s) 5 rfl rfl address₂ (by decide)
  have fromB : Cursor base 28 b := ⟨cursor.loaded,cursor.live,rfl⟩
  have three := cmp_at (j:=29) entry fromB .d .rax .rdx 2 rfl (by decide)
  have fromC : Cursor base 29 c := ⟨cursor.loaded,cursor.live,rfl⟩
  have aReg : b.getReg .d .rax = extended (leftByte s) := view_extended _
  have bReg : b.getReg .d .rdx = extended (rightByte s) := view_extended _
  have smaller : Cc.b.eval c.flags = decide (leftByte s < rightByte s) := by
    change Cc.b.eval (Flags.sub .d (b.getReg .d .rax) (b.getReg .d .rdx) b.flags) = _
    rw [aReg,bReg,byte_below]
  by_cases lt : leftByte s < rightByte s
  · have exit := branch_at (j:=35) entry fromC .b 12 2 true rfl (smaller.trans (decide_eq_true_eq.mpr lt)) (by decide)
    simpa only [keyBytesEvents,keyBytesAt,if_pos lt,List.append_nil,keyExit] using
      one.append (two.append (three.append exit))
  · have next := branch_at (j:=30) entry fromC .b 12 2 false rfl (smaller.trans (decide_eq_false_iff_not.mpr lt)) (by decide)
    let d := c.setRip (sitePC base 30)
    have fromD : Cursor base 30 d := ⟨cursor.loaded,cursor.live,rfl⟩
    have greater : Cc.a.eval d.flags = decide (rightByte s < leftByte s) := by
      change Cc.a.eval (Flags.sub .d (b.getReg .d .rax) (b.getReg .d .rdx) b.flags) = _
      rw [aReg,bReg,byte_above]
    by_cases gt : rightByte s < leftByte s
    · have exit := branch_at (j:=40) entry fromD .a 28 2 true rfl (greater.trans (decide_eq_true_eq.mpr gt)) (by decide)
      simpa only [keyBytesEvents,keyBytesAt,if_neg lt,if_pos gt,keyExit] using
        one.append (two.append (three.append (next.append exit)))
    · have equal := branch_at (j:=31) entry fromD .a 28 2 false rfl (greater.trans (decide_eq_false_iff_not.mpr gt)) (by decide)
      simpa only [keyBytesEvents,keyBytesAt,if_neg lt,if_neg gt] using
        one.append (two.append (three.append (next.append equal)))

end Discv5.EntrySet.X86_64
