import Proofs.Discv5ActionARM64Stack
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed)
open Discv5.Model.Closer.ARM64 (compareFlags)

def available (s : State) : Nat := capacity s - bufferHeader - used s

def remainingWord (s : State) : Address := BitVec.ofNat 64 (available s)

theorem available_fits (s : State) : available s < 2^64 := by
  have limit := (s.mem.read64 (buffer s)).isLt
  change capacity s < 2^64 at limit
  unfold available bufferHeader
  omega

theorem available_nat (s : State) : (remainingWord s).toNat = available s := by
  unfold remainingWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (available_fits s)]

theorem available_word {actual : Nat} {s : State} (entry : Entry actual s) :
    s.mem.read64 (buffer s) - 24#64 - s.mem.read64 (countField s) = remainingWord s := by
  have usedFits := entry.usedFits
  rw [← entry.sizeHeader] at usedFits
  change 24 + used s ≤ capacity s at usedFits
  have low : 24#64 ≤ s.mem.read64 (buffer s) := by
    change 24 ≤ capacity s
    omega
  have count : s.mem.read64 (countField s) ≤ s.mem.read64 (buffer s) - 24#64 := by
    change used s ≤ (s.mem.read64 (buffer s) - 24#64).toNat
    rw [BitVec.toNat_sub_of_le low]
    change used s ≤ capacity s - 24
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le count, BitVec.toNat_sub_of_le low]
  exact (available_nat s).symm

def plain (s : State) (i : Nat) : Access := ⟨sitePC s.pc i, none, none⟩
def loadTrace (s : State) : List Access :=
  [plain s 7, plain s 8, plain s 9, ⟨sitePC s.pc 10, some (scratchField s, 8), none⟩,
   ⟨sitePC s.pc 11, some (countField s, 8), none⟩, ⟨sitePC s.pc 12, some (buffer s, 8), none⟩,
   plain s 13, plain s 14, plain s 15, plain s 16]

def preparation (s : State) : State :=
  let u := pushed s 6
  let u := u.writeReg64 (.gpr 28) (s.readReg64 .x0)
  let u := u.writeReg64 (.gpr 19) (kind s)
  let u := u.writeReg64 (.gpr 20) (s.readReg64 .x2)
  let u := u.writeReg64 (.gpr 21) (buffer s)
  let u := u.writeReg64 (.gpr 9) (s.mem.read64 (countField s))
  let u := u.writeReg64 (.gpr 10) (s.mem.read64 (buffer s))
  let u := u.writeReg64 (.gpr 10) (s.mem.read64 (buffer s) - 24#64)
  let u := u.writeReg64 (.gpr 10) (remainingWord s)
  let u := u.writeReg64 .x0 0
  (u.setPState (compareFlags (remainingWord s) (s.readReg64 .x2))).setPC (sitePC s.pc 17)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1800000 in
theorem prepare {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) (pushed s 6) (loadTrace s) (preparation s) := by
  let u7 := pushed s 6
  let u8 := writeAt u7 28 (s.readReg64 .x0) (sitePC s.pc 8)
  let u9 := writeAt u8 19 (kind s) (sitePC s.pc 9)
  let u10 := writeAt u9 20 (s.readReg64 .x2) (sitePC s.pc 10)
  let u11 := writeAt u10 21 (buffer s) (sitePC s.pc 11)
  let u12 := writeAt u11 9 (s.mem.read64 (countField s)) (sitePC s.pc 12)
  let u13 := writeAt u12 10 (s.mem.read64 (buffer s)) (sitePC s.pc 13)
  let u14 := writeAt u13 10 (s.mem.read64 (buffer s) - 24#64) (sitePC s.pc 14)
  let u15 := writeAt u14 10 (remainingWord s) (sitePC s.pc 15)
  let u16 := writeAt u15 0 0 (sitePC s.pc 16)
  have memory := pushed_frame entry 6 (by decide)
  have readScratch := memory.readable _ _ entry.scratchReadable
  have readCount := memory.readable _ _ entry.countReadable
  have readSize := memory.readable _ _ entry.sizeReadable
  have e7 := write_site (u := u7) entry memory 7 entry.running rfl 28 (s.readReg64 .x0) none
    (move_gpr s.pc u7 (.gpr 28) .x0) rfl
  have e8 := write_site (u := u8) entry memory 8 entry.running rfl 19 (kind s) none
    (move_gpr s.pc u8 (.gpr 19) .x1) rfl
  have e9 := write_site (u := u9) entry memory 9 entry.running rfl 20 (s.readReg64 .x2) none
    (move_gpr s.pc u9 (.gpr 20) .x2) rfl
  have loadScratch : (program s.pc).evalInst instructions[10]! u10 = (u10.writeReg64 (.gpr 21) (buffer s)).advancePC := by
    have h := load_gpr s.pc u10 21 28 16 readScratch
    change (program s.pc).evalInst instructions[10]! u10 =
      (u10.writeReg64 (.gpr 21) (u7.mem.read64 (scratchField s))).advancePC at h
    rw [pushed_scratch entry] at h
    exact h
  have e10 := write_site (u := u10) entry memory 10 entry.running rfl 21 (buffer s) (some (scratchField s, 8)) loadScratch rfl
  have loadCount : (program s.pc).evalInst instructions[11]! u11 =
      (u11.writeReg64 (.gpr 9) (s.mem.read64 (countField s))).advancePC := by
    have h := load_gpr s.pc u11 9 21 16 readCount
    change (program s.pc).evalInst instructions[11]! u11 =
      (u11.writeReg64 (.gpr 9) (u7.mem.read64 (countField s))).advancePC at h
    rw [pushed_count entry] at h
    exact h
  have e11 := write_site (u := u11) entry memory 11 entry.running rfl 9 (s.mem.read64 (countField s))
    (some (countField s, 8)) loadCount rfl
  have loadSize : (program s.pc).evalInst instructions[12]! u12 =
      (u12.writeReg64 (.gpr 10) (s.mem.read64 (buffer s))).advancePC := by
    have permit : u12.mem.canRead (u12.readReg64 (.gpr 21) + 0#64) 8 = true := by
      rw [BitVec.add_zero]
      exact readSize
    have h := load_gpr s.pc u12 10 21 0 permit
    change (program s.pc).evalInst instructions[12]! u12 =
      (u12.writeReg64 (.gpr 10) (u7.mem.read64 (buffer s + 0#64))).advancePC at h
    rw [BitVec.add_zero, pushed_size entry] at h
    exact h
  have obsSize : observe u12 instructions[12]! = ⟨u12.pc, some (buffer s, 8), none⟩ := by
    change (⟨u12.pc, some (buffer s + 0#64, 8), none⟩ : Access) = _
    rw [BitVec.add_zero]
  have e12 := write_site (u := u12) entry memory 12 entry.running rfl 10 (s.mem.read64 (buffer s))
    (some (buffer s, 8)) loadSize obsSize
  have e13 := write_site (u := u13) entry memory 13 entry.running rfl 10 (s.mem.read64 (buffer s) - 24#64) none
    (sub_imm s.pc u13 (.gpr 10) (.gpr 10) 24) rfl
  have subCount : (program s.pc).evalInst instructions[14]! u14 = (u14.writeReg64 (.gpr 10) (remainingWord s)).advancePC := by
    have next := sub_gpr s.pc u14 (.gpr 10) (.gpr 10) (.gpr 9)
    change (program s.pc).evalInst instructions[14]! u14 = (u14.writeReg64 (.gpr 10)
      (s.mem.read64 (buffer s) - 24#64 - s.mem.read64 (countField s))).advancePC at next
    rwa [available_word entry] at next
  have e14 := write_site (u := u14) entry memory 14 entry.running rfl 10 (remainingWord s) none subCount rfl
  have e15 := write_site (u := u15) entry memory 15 entry.running rfl 0 0 none rfl rfl
  have compare : (program s.pc).evalInst instructions[16]! u16 = preparation s := by
    have compareStep := compare_gpr s.pc u16 (.gpr 10) (.gpr 20)
    change (program s.pc).evalInst instructions[16]! u16 =
      (u16.setPState (compareFlags (remainingWord s) (s.readReg64 .x2))).advancePC at compareStep
    rw [compareStep]
    change (u16.setPState (compareFlags (remainingWord s) (s.readReg64 .x2))).setPC (sitePC s.pc 16 + 4#64) = _
    rw [site_advance]
    rfl
  have e16 := scalar_site (u := u16) entry memory 16 entry.running rfl (plain s 16) compare rfl
  exact ((((((((e7.append e8).append e9).append e10).append e11).append e12).append e13).append e14).append e15).append e16

def afterCapacity (s : State) : State :=
  (preparation s).setPC (if available s < size s then retirePC s.pc else sitePC s.pc 18)

theorem check_capacity {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) (preparation s) [plain s 17] (afterCapacity s) := by
  apply scalar_site (u := preparation s) entry (pushed_frame entry 6 (by decide)) 17 entry.running rfl (plain s 17)
  · have jump := branch_low s.pc (preparation s) 44 (remainingWord s) (s.readReg64 .x2) rfl
    change (program s.pc).evalInst instructions[17]! (preparation s) = _ at jump
    change (program s.pc).evalInst instructions[17]! (preparation s) = _
    rw [jump, available_nat]
    unfold afterCapacity
    by_cases short : available s < size s
    · have known : available s < (s.readReg64 .x2).toNat := short
      rw [if_pos short, if_pos known]
      change (preparation s).setPC (sitePC s.pc 17 + 44#64) = _
      rw [branch_target]
    · have known : ¬available s < (s.readReg64 .x2).toNat := short
      rw [if_neg short, if_neg known]
      change (preparation s).setPC (sitePC s.pc 17 + 4#64) = _
      rw [site_advance]
  · rfl

end Discv5.Action.ARM64
