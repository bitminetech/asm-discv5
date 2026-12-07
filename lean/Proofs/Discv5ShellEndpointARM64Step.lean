import Proofs.Discv5ShellEndpointARM64Memory
import Proofs.Discv5IPLANARM64
import Std.Tactic.BVDecide

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline

def writeAt (s : State) (r : BitVec 5) (v pc : Address) : State :=
  (s.writeReg64 (.gpr r) v).setPC pc

def memoryAt (s : State) (m : Memory) (pc : Address) : State := (s.setMem m).setPC pc

theorem widen_w32 {width : Nat} (value : BitVec width) (fits : width ≤ 32) :
    ((value.zeroExtend 64).truncate 32).zeroExtend 64 = value.zeroExtend 64 := by
  change ((value.setWidth 64).setWidth 32).setWidth 64 = value.setWidth 64
  rw [BitVec.setWidth_setWidth_of_le value (by decide : 32 ≤ 64),
    BitVec.setWidth_setWidth (by omega : ¬ (32 < width ∧ 32 < 64))]

theorem widening_preserves {width target : Nat} (x y : BitVec width) (fits : width ≤ target) :
    x.zeroExtend target = y.zeroExtend target ↔ x = y := by
  constructor
  · intro equal
    have truncated := congrArg (BitVec.setWidth width) equal
    change (x.setWidth target).setWidth width = (y.setWidth target).setWidth width at truncated
    simpa only [BitVec.setWidth_setWidth_of_le _ fits, BitVec.setWidth_eq] using truncated
  · exact congrArg (BitVec.zeroExtend target)

theorem site_advance (pc : Address) (site : Nat) : sitePC pc site + 4#64 = sitePC pc (site+1) := by
  unfold sitePC
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
    Nat.mul_succ]

theorem eval_load64 (profile : Profile) (base : Address) (s : State) (dst src : BitVec 5)
    (offset : Address) (allow : s.mem.canRead (s.readReg64 (.gpr src) + offset) 8 = true) :
    (program profile base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) offset)) s =
      writeAt s dst (s.mem.read64 (s.readReg64 (.gpr src) + offset)) (s.pc + 4#64) := by
  change (if !(s.mem.canRead _ 8) then _ else _) = _
  rw [allow]
  rfl

theorem eval_load32 (profile : Profile) (base : Address) (s : State) (dst src : BitVec 5)
    (offset : Address) (allow : s.mem.canRead (s.readReg64 (.gpr src) + offset) 4 = true) :
    (program profile base).evalInst (.ldr .W32 .W32 false (.gpr dst) (.Offset (.gpr src) offset)) s =
      writeAt s dst ((s.mem.read32 (s.readReg64 (.gpr src) + offset)).zeroExtend 64) (s.pc + 4#64) := by
  change (if !(s.mem.canRead _ 4) then _ else _) = _
  rw [allow]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  let v := s.mem.read32 (s.readReg64 (.gpr src) + offset)
  have extend : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by simp [BitVec.truncate, BitVec.zeroExtend]
  change writeAt s dst (((v.zeroExtend 64).truncate 32).zeroExtend 64) (s.pc + 4#64) = _
  rw [extend]

theorem eval_store (profile : Profile) (base : Address) (s : State) (src : Reg) (p : BitVec 5)
    (offset : Address) (size : MemWidth)
    (allow : s.mem.canWrite (s.readReg64 (.gpr p) + offset) size.bytes = true) :
    (program profile base).evalInst (.str size src (.Offset (.gpr p) offset)) s =
      memoryAt s (s.mem.writeSized size (s.readReg64 (.gpr p) + offset) (s.readReg64 src)) (s.pc + 4#64) := by
  change (if !(s.mem.canWrite _ size.bytes) then _ else _) = _
  rw [allow]
  rfl

theorem eval_store_pair (profile : Profile) (base : Address) (s : State) (lo hi : Reg)
    (p : BitVec 5) (offset : Address)
    (first : s.mem.canWrite (s.readReg64 (.gpr p) + offset) 8 = true)
    (second : s.mem.canWrite (s.readReg64 (.gpr p) + offset + 8#64) 8 = true) :
    (program profile base).evalInst (.stp .W64 lo hi (.Offset (.gpr p) offset)) s =
      memoryAt s ((s.mem.write64 (s.readReg64 (.gpr p) + offset) (s.readReg64 lo)).write64
        (s.readReg64 (.gpr p) + offset + 8#64) (s.readReg64 hi)) (s.pc + 4#64) := by
  change (if !(s.mem.canWrite _ 8 && s.mem.canWrite _ 8) then _ else _) = _
  rw [first, second]
  rfl

theorem eval_load_pair (profile : Profile) (base : Address) (s : State) (lo hi p : BitVec 5)
    (offset : Address)
    (first : s.mem.canRead (s.readReg64 (.gpr p) + offset) 8 = true)
    (second : s.mem.canRead (s.readReg64 (.gpr p) + offset + 8#64) 8 = true) :
    (program profile base).evalInst (.ldp .W64 false (.gpr lo) (.gpr hi) (.Offset (.gpr p) offset)) s =
      writeAt (s.writeReg64 (.gpr lo) (s.mem.read64 (s.readReg64 (.gpr p) + offset))) hi
        (s.mem.read64 (s.readReg64 (.gpr p) + offset + 8#64)) (s.pc + 4#64) := by
  change (if !(s.mem.canRead (s.readReg64 (.gpr p) + offset) 8 &&
      s.mem.canRead (s.readReg64 (.gpr p) + offset + 8#64) 8) then _ else _) = _
  rw [first, second]
  rfl

theorem eval_load16 (profile : Profile) (base : Address) (s : State) (dst src : BitVec 5)
    (offset : Address) (allow : s.mem.canRead (s.readReg64 (.gpr src) + offset) 2 = true) :
    (program profile base).evalInst (.ldr .W32 .H16 false (.gpr dst) (.Offset (.gpr src) offset)) s =
      writeAt s dst ((s.mem.read16 (s.readReg64 (.gpr src) + offset)).zeroExtend 64) (s.pc + 4#64) := by
  change (if !(s.mem.canRead _ 2) then _ else _) = _
  rw [allow]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  let v := s.mem.read16 (s.readReg64 (.gpr src) + offset)
  change writeAt s dst (((v.zeroExtend 64).truncate 32).zeroExtend 64) (s.pc + 4#64) = _
  rw [widen_w32 v (by decide)]

theorem eval_load8 (profile : Profile) (base : Address) (s : State) (dst src : BitVec 5)
    (offset : Address) (allow : s.mem.canRead (s.readReg64 (.gpr src) + offset) 1 = true) :
    (program profile base).evalInst (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) offset)) s =
      writeAt s dst ((s.mem.read8 (s.readReg64 (.gpr src) + offset)).zeroExtend 64) (s.pc + 4#64) := by
  change (if !(s.mem.canRead _ 1) then _ else _) = _
  rw [allow]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  let v := s.mem.read8 (s.readReg64 (.gpr src) + offset)
  change writeAt s dst (((v.zeroExtend 64).truncate 32).zeroExtend 64) (s.pc + 4#64) = _
  rw [widen_w32 v (by decide)]

end Discv5.ShellEndpoint.ARM64
