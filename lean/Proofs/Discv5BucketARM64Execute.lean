import Proofs.Discv5BucketARM64

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline

def savePair (s : State) (addr : Address) (a b : Reg) : State :=
  s.setMem ((s.mem.write64 addr (s.readReg64 a)).write64 (addr + 8) (s.readReg64 b))

def loadPair (s : State) (addr : Address) (a b : Reg) : State :=
  (s.writeReg64 a (s.mem.read64 addr)).writeReg64 b (s.mem.read64 (addr + 8))

theorem sp_aligned {s : State} (aligned : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  unfold State.spAligned
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change s.sp.toNat &&& (2 ^ 4 - 1) = 0
  rwa [Nat.and_two_pow_sub_one_eq_mod]

theorem save_first (base : Address) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp - 96#64) 8 = true)
    (right : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s =
      ((savePair s (s.sp - 96#64) (.gpr 29) .lr).writeReg64 .sp (s.sp - 96#64)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + (-96#64)) 8 && s.mem.canWrite (s.sp + (-96#64) + 8) 8) then _ else _) = _
  rw [← BitVec.sub_eq_add_neg, left, right]
  change ((savePair s (s.sp + (-96#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-96#64))).advancePC = _
  rw [← BitVec.sub_eq_add_neg]

theorem save_offset (base : Address) (s : State) (off : Address) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset .sp off)) s =
      (savePair s (s.sp + off) a b).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem load_offset (base : Address) (s : State) (off : Address) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + off) 8 = true)
    (right : s.mem.canRead (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) s =
      (loadPair s (s.sp + off) a b).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem load_last (base : Address) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead s.sp 8 = true) (right : s.mem.canRead (s.sp + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s =
      (loadPair (s.writeReg64 .sp (s.sp + 96)) s.sp (.gpr 29) .lr).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

private theorem add_with_carry_clear (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  change ((0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).toNat % 2 ^ 64) = (a + b).toNat
  simp only [BitVec.zero_add, BitVec.toNat_add, BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65)]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm b.toNat a.toNat]

theorem add_imm (base : Address) (s : State) (dst src : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD dst src imm false) s =
      (s.writeReg64 dst (s.readReg64 src + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1).advancePC = _
  rw [add_with_carry_clear]

def lowered (s : State) : State :=
  let pair := AddWithCarry64 (s.readReg64 .x0) (~~~(240 : Address)) true
  ((s.writeReg64 .x0 pair.1).setPState pair.2).advancePC

theorem subtract_240 (base : Address) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .x0 .x0 240 false) s = lowered s := rfl

private theorem sum_nat (d : Address) :
    (1#65 + ((~~~(240 : Address)).zeroExtend 65 + d.zeroExtend 65)).toNat = 2 ^ 64 - 240 + d.toNat := by
  have bound := d.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65), BitVec.toNat_not]
  change (1 + ((2 ^ 64 - 1 - 240 + d.toNat) % 2 ^ 65)) % 2 ^ 65 = _
  omega

private theorem result_of_higher (d : Address) :
    let pair := AddWithCarry64 d (~~~(240 : Address)) true
    (if ConditionHolds .HI pair.2 then pair.1 else 0) = BitVec.ofNat 64 (d.toNat - 240) := by
  let sum := 1#65 + ((~~~(240 : Address)).zeroExtend 65 + d.zeroExtend 65)
  have carry : sum.msb = decide (240 ≤ d.toNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.msb_eq_true_iff_two_mul_ge, decide_eq_true_eq]
    change 2 * (1#65 + ((~~~(240 : Address)).zeroExtend 65 + d.zeroExtend 65)).toNat ≥ 2 ^ 65 ↔ _
    rw [sum_nat]
    omega
  change (if sum.msb && !(sum.truncate 64 == 0#64) then sum.truncate 64 else 0) = _
  rw [carry]
  by_cases above : 240 ≤ d.toNat
  · have small := d.isLt
    have truncated : sum.truncate 64 = BitVec.ofNat 64 (d.toNat - 240) := by
      apply BitVec.eq_of_toNat_eq
      change (1#65 + ((~~~(240 : Address)).zeroExtend 65 + d.zeroExtend 65)).toNat % 2 ^ 64 =
        (d.toNat - 240) % 2 ^ 64
      rw [sum_nat]
      omega
    rw [truncated]
    by_cases zero : BitVec.ofNat 64 (d.toNat - 240) = 0#64 <;> simp [above, zero]
  · have zero : d.toNat - 240 = 0 := by omega
    simp [above, zero]

theorem select_bucket (base : Address) (s : State) :
    (program base).evalInst (.condSelect .W64 .CSEL .x0 .x0 .xzr .HI) (lowered s) =
      ((lowered s).writeReg64 .x0 (BitVec.ofNat 64 ((s.readReg64 .x0).toNat - 240))).advancePC := by
  let pair := AddWithCarry64 (s.readReg64 .x0) (~~~(240 : Address)) true
  change (((lowered s).writeReg64 .x0 (if ConditionHolds .HI pair.2 then pair.1 else 0)).advancePC) = _
  rw [result_of_higher]

end Discv5.Bucket.ARM64
