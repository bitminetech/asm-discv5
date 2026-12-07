import Proofs.Discv5ShellSockaddrARM64Memory
import Proofs.Discv5IPLANARM64

namespace Discv5.ShellSockaddr.ARM64

open Arm64 Discv5.Baseline

def writeAt (s : State) (r : BitVec 5) (v pc : Address) : State :=
  (s.writeReg64 (.gpr r) v).setPC pc

def memoryAt (s : State) (m : Memory) (pc : Address) : State := (s.setMem m).setPC pc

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

def compare (s : State) (value expected pc : Address) : State :=
  (s.setPState (AddWithCarry64 value (~~~expected) true).2).setPC pc

theorem eval_compare (profile : Profile) (base : Address) (s : State) (r : Reg) (n : BitVec 12) :
    (program profile base).evalInst (.addSubImm .W64 .SUBS .xzr r n false) s =
      compare s (s.readReg64 r) (n.zeroExtend 64) (s.pc + 4#64) := rfl

theorem eval_bne (profile : Profile) (base : Address) (s : State) (value target pc delta : Address) :
    (program profile base).evalInst (.bCond .NE delta) (compare s value target pc) =
      (s.setPState (AddWithCarry64 value (~~~target) true).2).setPC
        (if value = target then pc + 4#64 else pc + delta) := by
  change (if !(AddWithCarry64 value (~~~target) true).2.z then _ else _) = _
  rw [Discv5.IPLAN.ARM64.cmp64_eq]
  by_cases eq : value = target <;> simp [eq, compare, State.setPC, State.advancePC]

end Discv5.ShellSockaddr.ARM64
