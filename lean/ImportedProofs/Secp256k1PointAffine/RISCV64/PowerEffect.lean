import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerAdmission
import Proofs.P256ModPow.RISCVPlatform

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess)
open Crypto.P256.ModPow.RISCV64 (Invocation initialModulus initialBase initialExponent stack destination scopeAt linked_platform)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (address_reconstruct)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

attribute [local irreducible] powerEntry powerInvocation Invocation.returned

private theorem inverse_value {base : Addr} (c : Invocation base) :
    (readLimbs c.returned.mem (destination c.cpu).base).value =
      Crypto.P256.ModPow.referenceValue (initialModulus c.cpu) (initialBase c.cpu) (initialExponent c.cpu) := by
  have mBound : initialModulus c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have zBound : initialBase c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have eBound : initialExponent c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have resultBound : (readLimbs c.returned.mem (destination c.cpu).base).value < 256 ^ 32 := (readLimbs _ _).value_lt
  have inverseBound : Crypto.P256.ModPow.referenceValue (initialModulus c.cpu)
      (initialBase c.cpu) (initialExponent c.cpu) < 256 ^ 32 :=
    (Nat.mod_lt _ c.operands.positive).trans mBound
  have bytes := congrArg ofLE (c.result_bytes (BorrowAgreement.refl _ _))
  change ofLE (toLE 32 (readLimbs c.returned.mem (destination c.cpu).base).value) =
    ofLE (Crypto.P256.ModPow.referenceBytes (toLE 32 (initialModulus c.cpu))
      (toLE 32 (initialBase c.cpu)) (toLE 32 (initialExponent c.cpu))) at bytes
  simpa only [Crypto.P256.ModPow.referenceBytes, ofLE_toLE,
    Nat.mod_eq_of_lt mBound, Nat.mod_eq_of_lt zBound, Nat.mod_eq_of_lt eBound,
    Nat.mod_eq_of_lt resultBound, Nat.mod_eq_of_lt inverseBound] using bytes

theorem write_event {a : Access} {p : Addr} (w : Writes p a) : (memoryEvent a).writes p := by
  cases a with
  | fetch | read => exact w.elim
  | write addr width => exact ⟨(p - addr).toNat, w, (address_reconstruct _ _).symm⟩

structure PowerReturned (s t : CPU) : Prop where
  pc : t.pc = s.pc + 0x46#64
  sp : t.reg 2 = s.reg 2 - 176#64
  xy : t.reg 9 = s.reg 10
  point : t.reg 18 = s.reg 11
  table : t.reg 27 = s.pc + 0x7a8#64
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = (powerEntry s).reg r
  inverse : (readLimbs t.mem (s.reg 2 - 176#64)).value =
    Crypto.P256.ModPow.referenceValue prime (readLimbs s.mem ((callInput s).base + 64#64)).value inverseExponent
  frame : ∀ p, ¬(stack (powerEntry s)).Contains p → ¬(destination (powerEntry s)).Contains p →
    t.mem.cells p = (powerEntry s).mem.cells p

private theorem power_out_value {s : CPU} (c : WrapperEntry s) {t : CPU}
    (agreement : OctetAgreement (powerInvocation c).returned t)
    (entryReg : ∀ r : Reg, (powerInvocation c).cpu.reg r = (powerEntry s).reg r) :
    (readLimbs t.mem (s.reg 2 - 176#64)).value =
      Crypto.P256.ModPow.referenceValue prime (readLimbs s.mem ((callInput s).base + 64#64)).value inverseExponent := by
  let inv := powerInvocation c
  have cpu : inv.cpu = powerView s := powerInvocation_cpu c
  have addr : (destination inv.cpu).base = s.reg 2 - 176#64 :=
    (entryReg 10).trans (power_entry s).destination
  have modEq : initialModulus inv.cpu = prime :=
    (congrArg initialModulus cpu).trans (power_modulus c)
  have baseEq : initialBase inv.cpu = (readLimbs s.mem ((callInput s).base + 64#64)).value :=
    (congrArg initialBase cpu).trans (power_base_value c)
  have expEq : initialExponent inv.cpu = inverseExponent :=
    (congrArg initialExponent cpu).trans (power_exponent_value c)
  calc
    _ = (readLimbs inv.returned.mem (destination inv.cpu).base).value :=
      ((congrArg (fun x => (readLimbs t.mem x).value) addr).symm).trans
        (congrArg _ (limbs_octets agreement.memory _)).symm
    _ = _ := (inverse_value inv).trans
      ((congrArg (fun m => Crypto.P256.ModPow.referenceValue m (initialBase inv.cpu) (initialExponent inv.cpu)) modEq).trans
        (congrArg₂ (Crypto.P256.ModPow.referenceValue prime) baseEq expEq))

private theorem power_child {s : CPU} (c : WrapperEntry s) :
    ∃ t, Replay (familyAt s.pc) (powerEntry s) (powerInvocation c).trace t ∧
      OctetAgreement (powerInvocation c).returned t := by
  let inv := powerInvocation c
  have cpu : inv.cpu = powerView s := powerInvocation_cpu c
  have entryAgree : OctetAgreement inv.cpu (powerEntry s) := cpu ▸ powerView_octets s
  have rights : RightsLift inv.cpu.mem (powerEntry s).mem := cpu ▸ view_rights _ _
  obtain ⟨t, run, agreement⟩ := replay_transport inv.execution entryAgree rights
  exact ⟨t, lift_child run, agreement⟩

private theorem power_out_frame {s t : CPU} (c : WrapperEntry s)
    (run : Replay (familyAt s.pc) (powerEntry s) (powerInvocation c).trace t) :
    ∀ p, ¬(stack (powerEntry s)).Contains p → ¬(destination (powerEntry s)).Contains p →
      t.mem.cells p = (powerEntry s).mem.cells p := by
  let inv := powerInvocation c
  have cpu : inv.cpu = powerView s := powerInvocation_cpu c
  intro p noStack noTarget
  apply replay_frame run p
  intro step listed a seen writes
  have allowed := inv.execution.borrowed_accesses inv.permissions step listed a seen
  have owned := allowed.2.1 p (write_event writes)
  rw [cpu, powerView_scope] at owned
  exact owned.elim noStack noTarget

private theorem octet_register {s t : CPU} (agreement : OctetAgreement s t) (r : Reg) :
    s.reg r = t.reg r :=
  congrArg (fun regs => (CPU.mk 0 regs t.mem).reg r) agreement.registers

private theorem power_entry_register {s : CPU} (c : WrapperEntry s) (r : Reg) :
    (powerInvocation c).cpu.reg r = (powerEntry s).reg r := by
  have agree : OctetAgreement (powerInvocation c).cpu (powerEntry s) :=
    powerInvocation_cpu c ▸ powerView_octets s
  exact octet_register agree r

private theorem power_return_register {s t : CPU} (c : WrapperEntry s)
    (agreement : OctetAgreement (powerInvocation c).returned t) (r : Reg) :
    t.reg r = (powerInvocation c).returned.reg r :=
  (octet_register agreement r).symm

private theorem power_out_pc {s t : CPU} (c : WrapperEntry s)
    (agreement : OctetAgreement (powerInvocation c).returned t) :
    t.pc = s.pc + 0x46#64 :=
  agreement.pc.symm.trans ((powerInvocation c).restored.2.1.trans
    ((power_entry_register c 1).trans (power_entry s).link))

private theorem power_out_saved {s t : CPU} (c : WrapperEntry s)
    (agreement : OctetAgreement (powerInvocation c).returned t)
    (i : Fin 13) :
    t.reg (frameSlot i.val).register =
      (powerEntry s).reg (frameSlot i.val).register :=
  (power_return_register c agreement _).trans
    (((powerInvocation c).restored.2.2 i).trans (power_entry_register c _))

private theorem power_out_sp {s t : CPU} (c : WrapperEntry s)
    (agreement : OctetAgreement (powerInvocation c).returned t) :
    t.reg 2 = s.reg 2 - 176#64 :=
  (power_return_register c agreement _).trans ((powerInvocation c).restored.1.trans
    ((power_entry_register c 2).trans (power_entry s).stack))

private theorem power_out_globals {s t : CPU} (c : WrapperEntry s)
    (agreement : OctetAgreement (powerInvocation c).returned t)
    (r : Reg) (kept : r = 3#5 ∨ r = 4#5) : t.reg r = (powerEntry s).reg r :=
  (power_return_register c agreement r).trans
    ((linked_platform (powerInvocation c).execution (powerInvocation c).code r kept).trans
      (power_entry_register c r))

private theorem power_returned {s t : CPU} (c : WrapperEntry s)
    (run : Replay (familyAt s.pc) (powerEntry s) (powerInvocation c).trace t)
    (agreement : OctetAgreement (powerInvocation c).returned t) : PowerReturned s t := by
  have start := power_entry s
  exact ⟨power_out_pc c agreement, power_out_sp c agreement,
    (power_out_saved c agreement 2).trans start.xy,
    (power_out_saved c agreement 3).trans start.point,
    (power_out_saved c agreement 12).trans start.table,
    power_out_globals c agreement, power_out_value c agreement (power_entry_register c),
    power_out_frame c run⟩

theorem power_effect {s : CPU} (c : WrapperEntry s) :
    ∃ t, Replay (familyAt s.pc) (powerEntry s) (powerInvocation c).trace t ∧ PowerReturned s t := by
  obtain ⟨t, run, agreement⟩ := power_child c
  exact ⟨t, run, power_returned c run agreement⟩

end Discv5.Imported.Secp256k1PointAffine.RISCV64
