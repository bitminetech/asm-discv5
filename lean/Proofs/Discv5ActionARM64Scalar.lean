import Proofs.Discv5ActionARM64Memory
import Proofs.Discv5CloserARM64

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry add_exact)

theorem move_gpr (base : Address) (s : State) (dst src : Reg) :
    (program base).evalInst (.logicalShift .W64 .ORR dst .xzr src .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 src)).advancePC := by
  change (s.writeReg64 dst (0#64 ||| (s.readReg64 src <<< (0 : Nat)))).advancePC = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

private theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem sub_imm (base : Address) (s : State) (dst src : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUB dst src imm false) s =
      (s.writeReg64 dst (s.readReg64 src - imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 src) (~~~(imm.zeroExtend 64)) true).1).advancePC = _
  rw [subtract]

theorem sub_gpr (base : Address) (s : State) (dst left right : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUB dst left right .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 left - s.readReg64 right)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 left)
    (~~~(s.readReg64 right <<< (0 : Nat))) true).1).advancePC = _
  rw [BitVec.shiftLeft_zero, subtract]

theorem add_gpr (base : Address) (s : State) (dst left right : Reg) :
    (program base).evalInst (.addSubShift .W64 .ADD dst left right .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 left + s.readReg64 right)).advancePC := by
  change (s.writeReg64 dst (evalAddSub .W64 .ADD (s.readReg64 left)
    (s.readReg64 right <<< (0 : Nat)) none).1).advancePC = _
  rw [BitVec.shiftLeft_zero, add_exact]

theorem compare_gpr (base : Address) (s : State) (left right : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr left right .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 left) (s.readReg64 right))).advancePC := by
  change (s.setPState (compareFlags (s.readReg64 left) (s.readReg64 right <<< (0 : Nat)))).advancePC = _
  rw [BitVec.shiftLeft_zero]

theorem branch_low (base : Address) (s : State) (off : Address) (left right : Address)
    (flags : s.pstate = compareFlags left right) :
    (program base).evalInst (.bCond .CC off) s =
      (if left.toNat < right.toNat then s.setPC (s.pc + off) else s.advancePC) := by
  change (if !s.pstate.c then s.setPC (s.pc + off) else s.advancePC) = _
  rw [flags, compare_carry]
  by_cases below : left.toNat < right.toNat
  · simp [below, show ¬ right.toNat ≤ left.toNat by omega]
  · simp [below, show right.toNat ≤ left.toNat by omega]

theorem load_gpr (basePC : Address) (s : State) (dst base : BitVec 5) (off : Address)
    (grant : s.mem.canRead (s.readReg64 (.gpr base) + off) 8 = true) :
    (program basePC).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr base) off)) s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (s.readReg64 (.gpr base) + off))).advancePC := by
  change (if !(s.mem.canRead (s.readReg64 (.gpr base) + off) 8) then _ else _) = _
  rw [grant]
  rfl

theorem store_gpr (basePC : Address) (s : State) (src base : BitVec 5) (off : Address)
    (grant : s.mem.canWrite (s.readReg64 (.gpr base) + off) 8 = true) :
    (program basePC).evalInst (.str .X64 (.gpr src) (.Offset (.gpr base) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr base) + off) (s.readReg64 (.gpr src)))).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 (.gpr base) + off) 8) then _ else _) = _
  rw [grant]
  rfl

def writeAt (s : State) (reg : BitVec 5) (value : Address) (pc : Address) : State :=
  (s.writeReg64 (.gpr reg) value).setPC pc

theorem site_advance (base : Address) (i : Nat) : sitePC base i + 4#64 = sitePC base (i + 1) := by
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * i + 4 = 4 * (i + 1) by omega]

theorem scalar_site {actual : Nat} {s u v : State} (entry : Entry actual s) (current : MemoryFrame s u.mem)
    (index : Fin 35) (run : u.status = .Running) (pc : u.pc = sitePC s.pc index)
    (event : Access) (effect : (program s.pc).evalInst instructions[index.val]! u = v)
    (observed : observe u instructions[index.val]! = event) : Replay s.pc (continuation s) u [event] v := by
  rw [← observed]
  exact call_site entry index (current.caller_image entry) run pc effect

theorem write_site {actual : Nat} {s u : State} (entry : Entry actual s) (current : MemoryFrame s u.mem)
    (index : Fin 35) (run : u.status = .Running) (pc : u.pc = sitePC s.pc index)
    (reg : BitVec 5) (value : Address) (read : Option (Address × Nat))
    (effect : (program s.pc).evalInst instructions[index.val]! u = (u.writeReg64 (.gpr reg) value).advancePC)
    (observed : observe u instructions[index.val]! = ⟨u.pc, read, none⟩) :
    Replay s.pc (continuation s) u [⟨sitePC s.pc index, read, none⟩]
      (writeAt u reg value (sitePC s.pc (index.val + 1))) := by
  apply scalar_site entry current index run pc
  · rw [effect]
    change (u.writeReg64 (.gpr reg) value).setPC (u.pc + 4#64) = _
    rw [pc, site_advance]
    rfl
  · rwa [pc] at observed

end Discv5.Action.ARM64
