import Proofs.Discv5ENRTextDecodeRISCV64Control

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

theorem ascii_range (byte : BitVec 8) (origin width : Nat) (originSmall : origin ≤ 255) (widthSmall : width ≤ 255) :
    (byte.zeroExtend 64 - BitVec.ofNat 64 origin).toNat < width ↔
      origin ≤ byte.toNat ∧ byte.toNat < origin+width := by
  have size := byte.isLt
  change byte.toNat < 256 at size
  have byteNat : (byte.zeroExtend 64).toNat = byte.toNat := by
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show byte.toNat < 2^64 by omega)]
  rw [BitVec.toNat_sub,byteNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show origin < 2^64 by omega)]
  omega

def afterRangeSub (s : Machine) (base : Address) (i : Fin 144) (scratch : GPR)
    (byte : BitVec 8) (imm : BitVec 12) : Machine :=
  linear s scratch (byte.zeroExtend 64 + imm.signExtend 64)
    (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)

def afterRangeTest (s : Machine) (base : Address) (i br : Fin 144) (scratch : GPR)
    (byte : BitVec 8) (imm : BitVec 12) (disp : BitVec 13) (origin width : Nat) : Machine :=
  let fall := sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width
  let dest := sitePC base br + disp.signExtend 64
  let staged := put (afterRangeSub s base i scratch byte imm) .nextPC fall
  if origin ≤ byte.toNat ∧ byte.toNat < origin+width then put (put staged .nextPC dest) .PC dest
  else put staged .PC fall

set_option maxHeartbeats 1700000 in
theorem range_test_observed {p : Placement} {s : Machine} {base : Address} (i br : Fin 144)
    (src scratch limit : GPR) (byte : BitVec 8) (imm : BitVec 12) (disp : BitVec 13)
    (origin width : Nat) (cursor : Cursor p base i s)
    (source : src.get s = some (byte.zeroExtend 64))
    (threshold : limit.get s = some (BitVec.ofNat 64 width)) (apart : limit ≠ scratch) (writable : scratch ≠ .x0)
    (sourceOp : (siteAt i).scalar = .ITYPE (imm,src.index,scratch.index,.ADDI))
    (branchOp : (siteAt br).scalar = .BTYPE (disp,limit.index,scratch.index,.BLTU))
    (fall : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base br)
    (ordinary : ExecutionBoundary p (afterRangeSub s base i scratch byte imm) base)
    (aligned : Sail.BitVec.access (sitePC base br + disp.signExtend 64) 0 = 0#1)
    (compressed : let stage := put (afterRangeSub s base i scratch byte imm) .nextPC (sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width)
      (currentlyEnabled .Ext_Zca).run stage = .ok true stage)
    (signed : imm.signExtend 64 = -(BitVec.ofNat 64 origin))
    (originSmall : origin ≤ 255) (widthSmall : width ≤ 255) :
    ObservedSteps base s (pcEvents base [(siteAt i).offset,(siteAt br).offset])
      (afterRangeTest s base i br scratch byte imm disp origin width) := by
  let a := afterRangeSub s base i scratch byte imm
  have ra := addi_at i src scratch imm (byte.zeroExtend 64) cursor sourceOp source
  have c : Cursor p base br a := by
    refine ⟨ordinary,?_⟩
    unfold a afterRangeSub
    rw [← fall]
    exact read_put _ _ _
  have op1 : scratch.get a = some (byte.zeroExtend 64 + imm.signExtend 64) :=
    linear_get_same _ _ _ _ writable
  have op2 : limit.get a = some (BitVec.ofNat 64 width) :=
    (linear_get_other _ _ _ _ _ apart).trans threshold
  have rb := branch_at br .below scratch limit disp (byte.zeroExtend 64 + imm.signExtend 64)
    (BitVec.ofNat 64 width) c branchOp op1 op2 aligned compressed
  have test : ((byte.zeroExtend 64 + imm.signExtend 64).toNat < (BitVec.ofNat 64 width).toNat) ↔
      (origin ≤ byte.toNat ∧ byte.toNat < origin+width) := by
    rw [signed,← BitVec.sub_eq_add_neg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show width < 2^64 by omega)]
    exact ascii_range byte origin width originSmall widthSmall
  have exactRun : (retireWithin base).run a = .ok true (afterRangeTest s base i br scratch byte imm disp origin width) := by
    unfold afterRangeTest
    dsimp only at rb
    by_cases inside : origin ≤ byte.toNat ∧ byte.toNat < origin+width
    · rw [if_pos inside]
      simpa only [Guard.test,test.mpr inside,decide_true,if_true] using rb
    · rw [if_neg inside]
      simpa only [Guard.test,show ¬ _ from fun h => inside (test.mp h),decide_false,Bool.false_eq_true,if_false] using rb
  have first : (retireWithin base).run s = .ok true a := ra
  have u := one_plain i cursor.ordinary cursor.pc first (by rw [sourceOp]; rfl)
  have v := one_plain br c.ordinary c.pc exactRun (by rw [branchOp]; rfl)
  exact u.append v

set_option maxHeartbeats 1700000 in
theorem range_test {p : Placement} {s : Machine} {base : Address} (i br : Fin 144)
    (src scratch limit : GPR) (byte : BitVec 8) (imm : BitVec 12) (disp : BitVec 13)
    (origin width : Nat) (cursor : Cursor p base i s)
    (source : src.get s = some (byte.zeroExtend 64))
    (threshold : limit.get s = some (BitVec.ofNat 64 width)) (apart : limit ≠ scratch) (writable : scratch ≠ .x0)
    (sourceOp : (siteAt i).scalar = .ITYPE (imm,src.index,scratch.index,.ADDI))
    (branchOp : (siteAt br).scalar = .BTYPE (disp,limit.index,scratch.index,.BLTU))
    (fall : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base br)
    (ordinary : ExecutionBoundary p (afterRangeSub s base i scratch byte imm) base)
    (aligned : Sail.BitVec.access (sitePC base br + disp.signExtend 64) 0 = 0#1)
    (compressed : let stage := put (afterRangeSub s base i scratch byte imm) .nextPC (sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width)
      (currentlyEnabled .Ext_Zca).run stage = .ok true stage)
    (signed : imm.signExtend 64 = -(BitVec.ofNat 64 origin))
    (originSmall : origin ≤ 255) (widthSmall : width ≤ 255) :
    RunsFor base 2 s (afterRangeTest s base i br scratch byte imm disp origin width) :=
  (range_test_observed i br src scratch limit byte imm disp origin width cursor source threshold apart writable
    sourceOp branchOp fall ordinary aligned compressed signed originSmall widthSmall).monitored

theorem range_result {s : Machine} {base : Address} (i br : Fin 144) (scratch : GPR)
    (byte : BitVec 8) (imm : BitVec 12) (disp : BitVec 13) (origin width : Nat) (writable : scratch ≠ .x0) :
    scratch.get (afterRangeTest s base i br scratch byte imm disp origin width) =
      some (byte.zeroExtend 64 + imm.signExtend 64) := by
  unfold afterRangeTest
  split <;> simp only [GPR.get_next,GPR.get_pc,afterRangeSub,linear_get_same _ _ _ _ writable]

theorem range_preserves {s : Machine} {base : Address} (i br : Fin 144) {scratch r : GPR}
    (byte : BitVec 8) (imm : BitVec 12) (disp : BitVec 13) (origin width : Nat) (diff : r ≠ scratch) :
    r.get (afterRangeTest s base i br scratch byte imm disp origin width) = r.get s := by
  unfold afterRangeTest
  split <;> simp only [GPR.get_next,GPR.get_pc,afterRangeSub,linear_get_other _ _ _ _ _ diff]

theorem range_memory {s : Machine} {base : Address} (i br : Fin 144) (scratch : GPR)
    (byte : BitVec 8) (imm : BitVec 12) (disp : BitVec 13) (origin width : Nat) :
    (afterRangeTest s base i br scratch byte imm disp origin width).mem = s.mem := by
  unfold afterRangeTest
  split <;> exact linear_memory _ _ _ _

theorem range_cursor {s : Machine} {base : Address} (i br : Fin 144) (scratch : GPR)
    (byte : BitVec 8) (imm : BitVec 12) (disp : BitVec 13) (origin width : Nat) :
    (afterRangeTest s base i br scratch byte imm disp origin width).regs.get? .PC = some
      (if origin ≤ byte.toNat ∧ byte.toNat < origin+width then sitePC base br + disp.signExtend 64
        else sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width) := by
  unfold afterRangeTest
  split <;> simp only [*] <;> exact read_put _ _ _

def afterEqualTest (s : Machine) (base : Address) (br : Fin 144) (byte expected : BitVec 8)
    (disp : BitVec 13) : Machine :=
  let fall := sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width
  let dest := sitePC base br + disp.signExtend 64
  let staged := put s .nextPC fall
  if byte = expected then put (put staged .nextPC dest) .PC dest else put staged .PC fall

theorem equal_test {p : Placement} {s : Machine} {base : Address} (br : Fin 144)
    (src expectedReg : GPR) (byte expected : BitVec 8) (disp : BitVec 13) (cursor : Cursor p base br s)
    (source : src.get s = some (byte.zeroExtend 64))
    (expectedRead : expectedReg.get s = some (expected.zeroExtend 64))
    (opcode : (siteAt br).scalar = .BTYPE (disp,expectedReg.index,src.index,.BEQ))
    (aligned : Sail.BitVec.access (sitePC base br + disp.signExtend 64) 0 = 0#1)
    (compressed : let stage := put s .nextPC (sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width)
      (currentlyEnabled .Ext_Zca).run stage = .ok true stage) :
    (retireWithin base).run s = .ok true (afterEqualTest s base br byte expected disp) := by
  have execute := branch_at br .equal src expectedReg disp (byte.zeroExtend 64) (expected.zeroExtend 64)
    cursor opcode source expectedRead aligned compressed
  dsimp only at execute
  unfold afterEqualTest
  have values : byte.zeroExtend 64 = expected.zeroExtend 64 ↔ byte = expected := by
    constructor
    · intro h
      have q := congrArg (BitVec.setWidth 8) h
      simpa [BitVec.zeroExtend] using q
    · intro h
      rw [h]
  by_cases hit : byte = expected
  · have condition : (byte.zeroExtend 64 == expected.zeroExtend 64) = true :=
      beq_iff_eq.mpr (values.mpr hit)
    rw [if_pos hit]
    simpa only [Guard.test,condition,if_true] using execute
  · have condition : (byte.zeroExtend 64 == expected.zeroExtend 64) = false :=
      Bool.eq_false_iff.mpr (fun h => hit (values.mp (beq_iff_eq.mp h)))
    rw [if_neg hit]
    simpa only [Guard.test,condition,Bool.false_eq_true,if_false] using execute

theorem equal_keeps {s : Machine} {base : Address} (br : Fin 144) (r : GPR)
    (byte expected : BitVec 8) (disp : BitVec 13) :
    r.get (afterEqualTest s base br byte expected disp) = r.get s := by
  unfold afterEqualTest
  split <;> simp only [GPR.get_next,GPR.get_pc]

theorem equal_memory {s : Machine} {base : Address} (br : Fin 144) (byte expected : BitVec 8) (disp : BitVec 13) :
    (afterEqualTest s base br byte expected disp).mem = s.mem := by
  unfold afterEqualTest
  split <;> rfl

theorem equal_pc {s : Machine} {base : Address} (br : Fin 144) (byte expected : BitVec 8) (disp : BitVec 13) :
    (afterEqualTest s base br byte expected disp).regs.get? .PC = some (if byte = expected
      then sitePC base br + disp.signExtend 64 else sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width) := by
  unfold afterEqualTest
  split <;> simp only [*] <;> exact read_put _ _ _

end Discv5.ENRTextDecode.RISCV64
