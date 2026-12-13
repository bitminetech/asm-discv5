import ImportedProofs.Secp256k1LiftX.RISCV64.PowerGeometry
import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerEffect
import Proofs.P256ModPow.RISCVResult

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModPow.RISCV64 (Invocation initialModulus initialBase initialExponent stack destination scopeAt)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (scopedView view_octets view_rights OctetAgreement limbs_octets replay_transport replay_frame write_event)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

def powBase (base : Addr) : Addr := (images base).address .power

noncomputable def powerView (base : Addr) (s : CPU) : CPU :=
  let entry := CallSite.candidate.entered s
  scopedView (scopeAt (powBase base) entry) entry

private theorem power_value {base : Addr} (c : Invocation base) :
    (readLimbs c.returned.mem (destination c.cpu).base).value =
      Crypto.P256.ModPow.referenceValue (initialModulus c.cpu) (initialBase c.cpu) (initialExponent c.cpu) := by
  have mBound : initialModulus c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have zBound : initialBase c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have eBound : initialExponent c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have resultBound : (readLimbs c.returned.mem (destination c.cpu).base).value < 256 ^ 32 := (readLimbs _ _).value_lt
  have powerBound : Crypto.P256.ModPow.referenceValue (initialModulus c.cpu)
      (initialBase c.cpu) (initialExponent c.cpu) < 256 ^ 32 :=
    (Nat.mod_lt _ c.operands.positive).trans mBound
  have bytes := congrArg ofLE (c.result_bytes (BorrowAgreement.refl _ _))
  change ofLE (toLE 32 (readLimbs c.returned.mem (destination c.cpu).base).value) =
    ofLE (Crypto.P256.ModPow.referenceBytes (toLE 32 (initialModulus c.cpu))
      (toLE 32 (initialBase c.cpu)) (toLE 32 (initialExponent c.cpu))) at bytes
  simpa only [Crypto.P256.ModPow.referenceBytes, ofLE_toLE,
    Nat.mod_eq_of_lt mBound, Nat.mod_eq_of_lt zBound, Nat.mod_eq_of_lt eBound,
    Nat.mod_eq_of_lt resultBound, Nat.mod_eq_of_lt powerBound] using bytes

structure PowerReturned (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = CallSite.candidate.resume base
  restoredStack : t.reg 2 = s.reg 2
  output : t.reg 9 = s.reg 9
  input : t.reg 18 = s.reg 18
  modulus : t.reg 27 = s.reg 27
  parity : t.reg 19 = s.reg 19
  result : (readLimbs t.mem (CallSite.candidate.pointers s).1).value =
    Crypto.P256.ModPow.referenceValue (readLimbs s.mem (s.reg 27)).value
      (readLimbs s.mem (CallSite.candidate.pointers s).2.1).value
      (readLimbs s.mem (CallSite.candidate.pointers s).2.2).value
  memory : ∀ p, ¬(stack (CallSite.candidate.entered s)).Contains p →
    ¬(destination (CallSite.candidate.entered s)).Contains p → t.mem.cells p = s.mem.cells p

private theorem agreed_register {s t : CPU} (same : OctetAgreement s t) (r : Reg) :
    s.reg r = t.reg r := congrArg (fun regs => (CPU.mk 0 regs t.mem).reg r) same.registers

attribute [local irreducible] Crypto.P256.ModPow.RISCV64.Invocation.returned

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8500000 in
theorem power_stage {base : Addr} {s : CPU}
    (located : s.pc = base + BitVec.ofNat 64 CallSite.candidate.startOffset)
    (grants : Grants base s) (child : Invocation (powBase base)) (view : child.cpu = powerView base s) :
    ∃ t, Replay (images base) s (observations CallSite.candidate.code s ++ child.trace) t ∧
      PowerReturned base s t := by
  let entry := CallSite.candidate.entered s
  have ptr : EnteredChild .candidate base s entry := CallSite.candidate.enters located
  have equivalent : OctetAgreement child.cpu entry := view ▸ view_octets _ _
  obtain ⟨t, ran, agrees⟩ := replay_transport child.execution equivalent (view ▸ view_rights _ _)
  have power := lift_power_replay ran
  have head := CallSite.candidate.replay grants located
  have keep (i : Fin 13) : t.reg (frameSlot i.val).register = entry.reg (frameSlot i.val).register :=
    ((agreed_register agrees _).symm.trans (child.restored.2.2 i)).trans (agreed_register equivalent _)
  have scalar (r : Reg) : child.cpu.reg r = entry.reg r := agreed_register equivalent r
  have effects (p : Addr) (awayStack : ¬(stack entry).Contains p)
      (awayOut : ¬(destination entry).Contains p) : t.mem.cells p = s.mem.cells p := by
    have unchanged := replay_frame power p (fun step member a seen writes => by
      have allowed := child.execution.borrowed_accesses child.permissions step member a seen
      have owned := allowed.2.1 p (write_event writes)
      rw [view] at owned
      exact owned.elim awayStack awayOut)
    exact unchanged.trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) ptr.memory)
  have updated : (readLimbs t.mem (destination child.cpu).base).value =
      (readLimbs child.returned.mem (destination child.cpu).base).value :=
    (congrArg Words.value (limbs_octets agrees.memory _)).symm
  have result := updated.trans (power_value child)
  have modEq : initialModulus child.cpu = (readLimbs s.mem (s.reg 27)).value := by
    change (readLimbs child.cpu.mem (child.cpu.reg 13)).value = _
    rw [limbs_octets equivalent.memory, scalar, ptr.modulus, ptr.memory]
  have baseEq : initialBase child.cpu = (readLimbs s.mem (CallSite.candidate.pointers s).2.1).value := by
    change (readLimbs child.cpu.mem (child.cpu.reg 11)).value = _
    rw [limbs_octets equivalent.memory, scalar, ptr.left, ptr.memory]
  have expEq : initialExponent child.cpu = (readLimbs s.mem (CallSite.candidate.pointers s).2.2).value := by
    change (readLimbs child.cpu.mem (child.cpu.reg 12)).value = _
    rw [limbs_octets equivalent.memory, scalar, ptr.right, ptr.memory]
  have target : (destination child.cpu).base = (CallSite.candidate.pointers s).1 :=
    (scalar 10).trans ptr.destination
  rw [target, modEq, baseEq, expEq] at result
  refine ⟨t, head.append power, ⟨?_, ?_, (keep 2).trans ptr.output, (keep 3).trans ptr.input,
    (keep 12).trans ptr.pool, (keep 4).trans ptr.parity, result, effects⟩⟩
  · exact agrees.pc.symm.trans (child.restored.2.1.trans ((scalar 1).trans ptr.link))
  · exact (agreed_register agrees 2).symm.trans (child.restored.1.trans ((scalar 2).trans ptr.stack))

end Discv5.Imported.Secp256k1LiftX.RISCV64
