import Proofs.Discv5ActionARM64Prepare
import Requirements.Discv5ZeroARM64

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed add_imm write64_bytes wordBytes)

theorem capacity_success {actual : Nat} {s : State} (entry : Entry actual s) (space : size s ≤ available s) :
    bufferHeader + used s + size s ≤ capacity s := by
  have sizeEq := entry.sizeHeader
  have usedValid := entry.usedFits
  unfold available at space
  omega

theorem allocated_output {actual : Nat} {s : State} (entry : Entry actual s) (space : size s ≤ available s) :
    ContainsSpan (loan s) (output s) (size s) := group_span (borrow_valid entry) (capacity_success entry space)

theorem written_count (s : State) : s.mem.read64 (countField s) + s.readReg64 .x2 = BitVec.ofNat 64 (used s + size s) := by
  unfold used size
  rw [BitVec.ofNat_add]
  simp

theorem output_valid {actual : Nat} {s : State} (entry : Entry actual s) (space : size s ≤ available s) :
    (Region.mk (output s) (size s)).Valid := by
  have own := borrow_valid entry
  have fits := capacity_success entry space
  have header := entry.requestFitsHeader
  change (buffer s).toNat + capacity s ≤ 2^64 at own
  change (output s).toNat + size s ≤ 2^64
  unfold output
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show bufferHeader + used s < 2^64 by unfold actionHeader at header; omega),
    Nat.mod_eq_of_lt (show (buffer s).toNat + (bufferHeader + used s) < 2^64 by unfold actionHeader at header; omega)]
  omega

theorem resume_outside_child {actual : Nat} {s : State} (entry : Entry actual s) :
    ¬ Discv5.Zero.ARM64.Within (childBase s.pc) 40 (resumePC s.pc) := by
  rintro ⟨i, fit, atChild⟩
  have child := Discv5.Bucket.ARM64.offset_in entry.childValid fit
  have caller : (callerCode s).Contains (resumePC s.pc) :=
    Discv5.Bucket.ARM64.offset_in entry.callerValid (i := 100) (by change 100 < 140; decide)
  exact entry.distinctCode _ caller (atChild.symm ▸ child)

def reserveTrace (s : State) : List Access :=
  [plain s 18, plain s 19, plain s 20, ⟨sitePC s.pc 21, none, some (countField s, 8)⟩,
   plain s 22, plain s 23, plain s 24]

def counted (s : State) : Memory :=
  (pushed s 6).mem.write64 (countField s) (BitVec.ofNat 64 (used s + size s))

theorem counted_frame {actual : Nat} {s : State} (entry : Entry actual s) : MemoryFrame s (counted s) := by
  unfold counted
  rw [write64_bytes]
  apply (pushed_frame entry 6 (by decide)).write
  intro i hi
  have valid := borrow_valid entry
  have enough := entry.usedFits
  change 24 + used s ≤ actual at enough
  have fits : 16 + 8 ≤ (loan s).size := by
    change 24 ≤ capacity s
    rw [entry.sizeHeader]
    omega
  change i < 8 at hi
  exact .inr (group_span valid (offset := 16) (width := 8) fits i hi)

def calleeEntry (s : State) : State :=
  let u := (afterCapacity s).writeReg64 (.gpr 22) (buffer s + 24#64)
  let u := u.writeReg64 (.gpr 22) (output s)
  let u := u.writeReg64 (.gpr 9) (BitVec.ofNat 64 (used s + size s))
  let u := u.setMem (counted s)
  let u := (u.writeReg64 .x0 (output s)).writeReg64 .x1 (s.readReg64 .x2)
  (u.writeReg64 .lr (resumePC s.pc)).setPC (childBase s.pc)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1800000 in
theorem reserve {actual : Nat} {s : State} (entry : Entry actual s) (space : size s ≤ available s) :
    Replay s.pc (continuation s) (afterCapacity s) (reserveTrace s) (calleeEntry s) := by
  let u18 := afterCapacity s
  let u19 := writeAt u18 22 (buffer s + 24#64) (sitePC s.pc 19)
  let u20 := writeAt u19 22 (output s) (sitePC s.pc 20)
  let u21 := writeAt u20 9 (BitVec.ofNat 64 (used s + size s)) (sitePC s.pc 21)
  let u22 := (u21.setMem (counted s)).setPC (sitePC s.pc 22)
  let u23 := writeAt u22 0 (output s) (sitePC s.pc 23)
  let u24 := writeAt u23 1 (s.readReg64 .x2) (sitePC s.pc 24)
  have memory := pushed_frame entry 6 (by decide)
  have at18 : u18.pc = sitePC s.pc 18 := by simp [u18, afterCapacity, Nat.not_lt_of_ge space, State.setPC]
  have e18 := write_site (u := u18) entry memory 18 entry.running at18 22 (buffer s + 24#64) none
    (add_imm s.pc u18 (.gpr 22) (.gpr 21) 24) (by rfl)
  have sum : buffer s + 24#64 + s.mem.read64 (countField s) = output s := by
    unfold output bufferHeader used
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    simp
  have addUsed : (program s.pc).evalInst instructions[19]! u19 = (u19.writeReg64 (.gpr 22) (output s)).advancePC := by
    have h := add_gpr s.pc u19 (.gpr 22) (.gpr 22) (.gpr 9)
    change (program s.pc).evalInst instructions[19]! u19 = (u19.writeReg64 (.gpr 22)
      (buffer s + 24#64 + s.mem.read64 (countField s))).advancePC at h
    rwa [sum] at h
  have e19 := write_site (u := u19) entry memory 19 entry.running rfl 22 (output s) none addUsed rfl
  have addCount : (program s.pc).evalInst instructions[20]! u20 =
      (u20.writeReg64 (.gpr 9) (BitVec.ofNat 64 (used s + size s))).advancePC := by
    have h := add_gpr s.pc u20 (.gpr 9) (.gpr 9) (.gpr 20)
    change (program s.pc).evalInst instructions[20]! u20 = (u20.writeReg64 (.gpr 9)
      (s.mem.read64 (countField s) + s.readReg64 .x2)).advancePC at h
    rwa [written_count] at h
  have e20 := write_site (u := u20) entry memory 20 entry.running rfl 9 (BitVec.ofNat 64 (used s + size s)) none addCount rfl
  have fits : 16 + 8 ≤ actual := by
    have count := entry.usedFits
    change 24 + used s ≤ actual at count
    omega
  have canWrite : u21.mem.canWrite (u21.readReg64 (.gpr 21) + 16#64) 8 = true := by
    change (pushed s 6).mem.canWrite (countField s) 8 = true
    unfold Memory.canWrite
    rw [write_permission _ _ _ _ memory.permissions]
    exact slice_write s.mem (buffer s) actual 16 8 entry.bufferWritable fits
  have store : (program s.pc).evalInst instructions[21]! u21 = u22 := by
    have h := store_gpr s.pc u21 9 21 16 canWrite
    change (program s.pc).evalInst instructions[21]! u21 = (u21.setMem (counted s)).advancePC at h
    rw [h]
    change (u21.setMem (counted s)).setPC (sitePC s.pc 21 + 4#64) = _
    rw [site_advance]
  have e21 := scalar_site (u := u21) entry memory 21 entry.running rfl ⟨sitePC s.pc 21, none, some (countField s, 8)⟩ store rfl
  have stable := counted_frame entry
  have e22 := write_site (u := u22) entry stable 22 entry.running rfl 0 (output s) none
    (move_gpr s.pc u22 .x0 (.gpr 22)) rfl
  have e23 := write_site (u := u23) entry stable 23 entry.running rfl 1 (s.readReg64 .x2) none
    (move_gpr s.pc u23 .x1 (.gpr 20)) rfl
  have call : (program s.pc).evalInst instructions[24]! u24 = calleeEntry s := by
    change ((u24.writeReg64 .lr (sitePC s.pc 24 + 4#64)).setPC (sitePC s.pc 24 + (-6416#64))) = _
    rw [call_resume, call_target]
    rfl
  have e24 := scalar_site (u := u24) entry stable 24 entry.running rfl (plain s 24) call rfl
  exact (((((e18.append e19).append e20).append e21).append e22).append e23).append e24

theorem zero_entry {actual : Nat} {s : State} (entry : Entry actual s) (space : size s ≤ available s) :
    Discv5.Zero.ARM64.Entry (calleeEntry s) := by
  have memory := counted_frame entry
  have parent := memory.caller_image entry 25
  have grant : (calleeEntry s).mem.canWrite (output s) (size s) = true := by
    change (counted s).canWrite (output s) (size s) = true
    unfold Memory.canWrite
    rw [write_permission _ _ _ _ memory.permissions]
    have fits := capacity_success entry space
    rw [entry.sizeHeader] at fits
    exact slice_write s.mem (buffer s) actual (bufferHeader + used s) (size s) entry.bufferWritable fits
  refine ⟨⟨⟨memory.child_image entry, entry.running, resume_outside_child entry⟩, rfl, grant, ?_⟩,
    entry.childValid, output_valid entry space, stack_aligned entry, parent.1, parent.2.1⟩
  intro addr code write
  obtain ⟨codeIndex, codeFit, rfl⟩ := code
  obtain ⟨index, fit, same⟩ := write
  change childBase s.pc + BitVec.ofNat 64 codeIndex = output s + BitVec.ofNat 64 index at same
  have inside := Discv5.Bucket.ARM64.offset_in entry.childValid codeFit
  have outside := entry.bufferApart _ (allocated_output entry space index fit)
  exact outside.2.1 (same ▸ inside)

end Discv5.Action.ARM64
