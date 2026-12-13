import ImportedProofs.Secp256k1PointAffine.ARM64.PowerAdmission
import ImportedProofs.Secp256k1PointAffine.ARM64.PowerEffect
import ImportedProofs.Secp256k1PointAffine.ARM64.Coordinates

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow.ARM64 (modulusValue originalBase exponentInput)

structure PowerRegisters (s t : Arm64.State) : Prop where
  stack : t.sp = localStack s
  result : t.readReg64 .x0 = localStack s
  pointZ : t.readReg64 .x1 = s.readReg64 .x1 + 64#64
  exponent : t.readReg64 .x2 = s.pc + BitVec.ofNat 64 exponentOffset
  modulus : t.readReg64 .x3 = s.pc + BitVec.ofNat 64 modulusOffset
  xy : t.readReg64 .x19 = s.readReg64 .x0
  point : t.readReg64 .x20 = s.readReg64 .x1
  table : t.readReg64 .x28 = s.pc + BitVec.ofNat 64 modulusOffset

attribute [local irreducible] entryState

private theorem call_keeps_gpr (s : Arm64.State) (displacement : Word) (r : BitVec 5)
    (notLink : r ≠ 30#5) :
    (Crypto.ChaCha20.ARM64.execute (.bl displacement) s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [call_state, reg_set_pc, Arm64.Reg.lr, reg_write_gpr]
  by_cases zero : r = 31#5 <;> simp [notLink, zero, Arm64.State.readReg64, Arm64.RegFile.read]

private theorem branch_args {s before : Arm64.State} (entered : Entered s before) (delta : Word) :
    PowerRegisters s (Crypto.ChaCha20.ARM64.execute (.bl delta) before) := by
  have save (r : BitVec 5) (h : r ≠ 30#5) := call_keeps_gpr before delta r h
  exact ⟨entered.stack, (save 0 (by decide)).trans entered.destination,
    (save 1 (by decide)).trans entered.z, (save 2 (by decide)).trans entered.exponent,
    (save 3 (by decide)).trans entered.modulus, (save 19 (by decide)).trans entered.xy,
    (save 20 (by decide)).trans entered.point, (save 28 (by decide)).trans entered.table⟩

theorem power_registers (s : Arm64.State) (grants : EntryGrants s) :
    PowerRegisters s (powerEntry s) :=
  branch_args (entry_effect s grants) _

theorem Prefix.invocation_registers {s : Arm64.State} {parent : BorrowScope} (path : Prefix s parent) :
    PowerRegisters s path.power.cpu := by
  rw [path.admitted]
  have regs := power_registers s path.grants
  exact ⟨regs.stack, regs.result, regs.pointZ, regs.exponent, regs.modulus, regs.xy, regs.point, regs.table⟩

structure AfterPowerRegisters (s t : Arm64.State) : Prop where
  stack : t.sp = localStack s
  xy : t.readReg64 .x19 = s.readReg64 .x0
  point : t.readReg64 .x20 = s.readReg64 .x1
  table : t.readReg64 .x28 = s.pc + BitVec.ofNat 64 modulusOffset

theorem PrefixReplay.registers {s : Arm64.State} {parent : BorrowScope} {path : Prefix s parent}
    (first : PrefixReplay path) : AfterPowerRegisters s first.out := by
  have before := path.invocation_registers
  have stack : first.out.sp = path.power.cpu.sp := first.outcome.stack
  have xy : first.out.readReg64 .x19 = path.power.cpu.readReg64 .x19 := first.outcome.saved 2
  have point : first.out.readReg64 .x20 = path.power.cpu.readReg64 .x20 := first.outcome.saved 3
  have table : first.out.readReg64 .x28 = path.power.cpu.readReg64 .x28 := first.outcome.saved 11
  exact ⟨stack.trans before.stack, xy.trans before.xy, point.trans before.point, table.trans before.table⟩

theorem PrefixReplay.inverse_value {s : Arm64.State} {parent : BorrowScope} {path : Prefix s parent}
    (first : PrefixReplay path) (z : Nat)
    (p : modulusValue path.power.cpu = prime) (input : originalBase path.power.cpu = z)
    (e : exponentInput path.power.cpu = inverseExponent) :
    CoordinateSlot.inverse.value first.out = Crypto.P256.ModPow.referenceValue prime z inverseExponent := by
  have regs := first.registers
  have inputRegs := path.invocation_registers
  have output := first.outcome.value
  rw [p, input, e, inputRegs.result] at output
  change (readLimbs first.out.mem first.out.sp).value = _
  rwa [regs.stack]

end Discv5.Imported.Secp256k1PointAffine.ARM64
