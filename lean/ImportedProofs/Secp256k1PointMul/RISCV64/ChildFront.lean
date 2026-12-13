import ImportedProofs.Secp256k1PointMul.RISCV64.ChildRun

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_advance)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute observations DataGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 16000

theorem LiveMemory.code_grants {base : Addr} {inv : Invocation base} {s : CPU}
    (state : LiveMemory inv s) (i : Image) :
    Crypto.Poly1305.RISCV64.CodeGrants ((familyAt base).bytes i) ((familyAt base).address i) s := by
  refine ⟨inv.codeAligned i, ?_⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro off fit
  exact (allPerm_true_iff _ _ _ _).mp (state.executable i) off (by
    change off < Crypto.Keccak256.byteLength ((familyAt base).bytes i) + 2
    omega)

private theorem execute_call (args : List Op) (jump : Op) (s : CPU) :
    execute (args ++ [jump]) s = jump.step (execute args s) :=
  List.foldl_append

def doubleFront : List Op := doubleArguments ++ [doubleJump]
def doubleEntry (s : CPU) : CPU := execute doubleFront s

private theorem double_shape {base : Addr} {s : CPU} (pc : s.pc = base + 0x9c#64) :
    doubleEntry s =
      { (execute doubleArguments s).put 1 (base + 0xa4#64) with pc := doubleBase base } := by
  rw [doubleEntry, doubleFront, execute_call]
  apply double_jump_effect
  rw [show (execute doubleArguments s).pc = s.pc + 4#64 by rw [double_arguments_effect]; rfl, pc, BitVec.add_assoc]
  rfl

theorem double_front_mem {base : Addr} {s : CPU} (pc : s.pc = base + 0x9c#64) :
    (doubleEntry s).mem = s.mem := by
  rw [double_shape pc, double_arguments_effect]
  rfl

theorem double_front_reg {base : Addr} {s : CPU} (pc : s.pc = base + 0x9c#64)
    (r : Reg) (different : r ≠ 1#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5) :
    (doubleEntry s).reg r = s.reg r := by
  rw [double_shape pc]
  change (((execute doubleArguments s).put 1 (base + 0xa4#64)).reg r) = _
  rw [double_arguments_effect]
  by_cases zero : r = 0
  · subst r
    rfl
  · simp (config := {decide := true}) only [reg_put, reg_advance, zero, if_false]
    rw [if_neg (show r ≠ 1 from different.1), if_neg (show r ≠ 11 from different.2.2), if_neg (show r ≠ 10 from different.2.1)]

theorem double_front {base : Addr} {inv : Invocation base} {s : CPU}
    (pc : s.pc = base + 0x9c#64) (sp : s.reg 2 = coreSP inv.cpu)
    (memory : LiveMemory inv s) (acc : SavedPoint s.mem (localRegion inv.cpu .accumulator).base) :
    Replay (familyAt base) s (observations doubleFront s) (doubleEntry s) ∧
      DoubleReady inv (doubleEntry s) := by
  have shape := double_shape pc
  have mem := double_front_mem pc
  have ready : DoubleReady inv (doubleEntry s) := by
    refine ⟨?_, ?_, (double_front_reg pc 2 (by decide)).trans sp,
      ?_, ?_, ?_, mem.symm ▸ acc⟩
    · exact ⟨mem.symm ▸ memory.loaded, mem.symm ▸ memory.executable, mem.symm ▸ memory.stackRead,
        mem.symm ▸ memory.stackWrite, mem.symm ▸ memory.modulusRead, mem.symm ▸ memory.b3Read,
        mem.symm ▸ memory.fieldValue, mem.symm ▸ memory.inverseValue, mem.symm ▸ memory.b3Value⟩
    · rw [shape]
    · rw [shape]
      change ((execute doubleArguments s).put 1 (base + 0xa4#64)).reg 1 = _
      simp (config := {decide := true}) only [reg_put, if_false, if_true]
    · rw [local_base, shape]
      change ((execute doubleArguments s).put 1 (base + 0xa4#64)).reg 10 = _
      rw [double_arguments_effect]
      simp (config := {decide := true}) only [reg_put, reg_advance, if_false, if_true,
        Local.offset, Nat.reduceSub]
      rw [sp]; exact (BitVec.add_zero _).symm
    · rw [local_base, shape]
      change ((execute doubleArguments s).put 1 (base + 0xa4#64)).reg 11 = _
      rw [double_arguments_effect]
      simp (config := {decide := true}) only [reg_put, reg_advance, if_false, if_true,
        Local.offset, Nat.reduceSub]
      rw [sp]; exact (BitVec.add_zero _).symm
  exact ⟨fragment_replay double_decodes pc memory.loaded (memory.code_grants .wrapper)
    (⟨rfl, rfl, rfl, trivial⟩ : DataGrants doubleFront s), ready⟩

def addFront : List Op := addArguments ++ [addJump]
def addEntry (s : CPU) : CPU := execute addFront s

private theorem add_shape {base : Addr} {s : CPU} (pc : s.pc = base + 0xa4#64) :
    addEntry s =
      { (execute addArguments s).put 1 (base + 0xae#64) with pc := addBase base } := by
  rw [addEntry, addFront, execute_call]
  apply add_jump_effect
  rw [show (execute addArguments s).pc = s.pc + 6#64 by rw [add_arguments_effect]; rfl, pc, BitVec.add_assoc]
  rfl

theorem add_front_mem {base : Addr} {s : CPU} (pc : s.pc = base + 0xa4#64) :
    (addEntry s).mem = s.mem := by
  rw [add_shape pc, add_arguments_effect]
  rfl

theorem add_front_reg {base : Addr} {s : CPU} (pc : s.pc = base + 0xa4#64)
    (r : Reg) (different : r ≠ 1#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5) :
    (addEntry s).reg r = s.reg r := by
  rw [add_shape pc]
  change (((execute addArguments s).put 1 (base + 0xae#64)).reg r) = _
  rw [add_arguments_effect]
  by_cases zero : r = 0
  · subst r
    rfl
  · simp (config := {decide := true}) only [reg_put, reg_advance, zero, if_false]
    rw [if_neg (show r ≠ 1 from different.1), if_neg (show r ≠ 12 from different.2.2.2), if_neg (show r ≠ 11 from different.2.2.1), if_neg (show r ≠ 10 from different.2.1)]

theorem add_front {base : Addr} {inv : Invocation base} {s : CPU}
    (pc : s.pc = base + 0xa4#64) (sp : s.reg 2 = coreSP inv.cpu)
    (memory : LiveMemory inv s) (acc : SavedPoint s.mem (localRegion inv.cpu .accumulator).base)
    (saved : SavedPoint s.mem (localRegion inv.cpu .base).base) :
    Replay (familyAt base) s (observations addFront s) (addEntry s) ∧
      AddReady inv (addEntry s) := by
  have shape := add_shape pc
  have mem := add_front_mem pc
  have ready : AddReady inv (addEntry s) := by
    refine ⟨?_, ?_, (add_front_reg pc 2 (by decide)).trans sp,
      ?_, ?_, ?_, ?_, mem.symm ▸ acc, mem.symm ▸ saved⟩
    · exact ⟨mem.symm ▸ memory.loaded, mem.symm ▸ memory.executable, mem.symm ▸ memory.stackRead,
        mem.symm ▸ memory.stackWrite, mem.symm ▸ memory.modulusRead, mem.symm ▸ memory.b3Read,
        mem.symm ▸ memory.fieldValue, mem.symm ▸ memory.inverseValue, mem.symm ▸ memory.b3Value⟩
    · rw [shape]
    · rw [shape]
      change ((execute addArguments s).put 1 (base + 0xae#64)).reg 1 = _
      simp (config := {decide := true}) only [reg_put, if_false, if_true]
    · rw [local_base, shape]
      change ((execute addArguments s).put 1 (base + 0xae#64)).reg 10 = _
      rw [add_arguments_effect]
      simp (config := {decide := true}) only [reg_put, reg_advance, if_false, if_true,
        Local.offset, Nat.reduceSub]
      rw [sp]
    · rw [local_base, shape]
      change ((execute addArguments s).put 1 (base + 0xae#64)).reg 11 = _
      rw [add_arguments_effect]
      simp (config := {decide := true}) only [reg_put, reg_advance, if_false, if_true,
        Local.offset, Nat.reduceSub]
      rw [sp]; exact (BitVec.add_zero _).symm
    · rw [local_base, shape]
      change ((execute addArguments s).put 1 (base + 0xae#64)).reg 12 = _
      rw [add_arguments_effect]
      simp (config := {decide := true}) only [reg_put, reg_advance, if_false, if_true,
        Local.offset, Nat.reduceSub]
      rw [sp]
  exact ⟨fragment_replay add_decodes pc memory.loaded (memory.code_grants .wrapper)
    (⟨rfl, rfl, rfl, rfl, trivial⟩ : DataGrants addFront s), ready⟩

end Discv5.Imported.Secp256k1PointMul.RISCV64
