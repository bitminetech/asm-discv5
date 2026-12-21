import ImportedProofs.Secp256k1Verify.RISCV64.PowerBound
import ImportedProofs.Secp256k1Verify.RISCV64.PowerAdmission
import ImportedProofs.Secp256k1LiftX.RISCV64.Children
import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerEffect
import ImportedProofs.Secp256k1Verify.RISCV64.PowerValue

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModPow (encodeMont referenceValue referenceBytes)
open Crypto.P256.ModPow.RISCV64 (Invocation initialModulus initialInverse initialBase initialExponent initialOne)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Discv5.Imported.Secp256k1LiftX.RISCV64 (lift_power_replay)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (OctetAgreement view_octets view_rights limbs_octets replay_transport replay_frame write_event)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

private theorem agreed_reg {s t : CPU} (same : OctetAgreement s t) (r : Reg) :
    s.reg r = t.reg r := congrArg (fun regs => (CPU.mk 0 regs t.mem).reg r) same.registers

attribute [local irreducible] Invocation.returned Site.calledState

def PowerTrace (s u : CPU) (events : List (List Access)) : Prop :=
  ∃ child : Invocation (powerBase s),
    OctetAgreement child.cpu (inverseSite.calledState u) ∧
    initialExponent child.cpu = initialExponent (inverseSite.calledState u) ∧
    events = observations inverseSite.path u ++ child.trace

theorem CallableEntry.power_child {s u : CPU} {pre : List (List Access)} (h : CallableEntry s)
    (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 inverseSite.argumentOffset)
    (sp : u.reg 2 = s.reg 2 - 944#64) (orderPtr : u.reg 25 = s.pc + 0x1820#64)
    (modulo : Modulus (initialModulus (inverseSite.calledState u)) (initialInverse (inverseSite.calledState u)))
    (reduced : initialBase (inverseSite.calledState u) < initialModulus (inverseSite.calledState u))
    (one : initialOne (inverseSite.calledState u) =
      encodeMont (initialModulus (inverseSite.calledState u)) 1) :
    ∃ t events, Replay (images s.pc) u events t ∧
      t.pc = s.pc + 0x5e4#64 ∧ t.reg 2 = u.reg 2 ∧
      events.length ≤ (observations inverseSite.path u).length + Crypto.P256.ModPow.RISCV64.verifyStepBound ∧
      (∀ i : Fin 13, t.reg (frameSlot i.val).register =
        (inverseSite.calledState u).reg (frameSlot i.val).register) ∧
      (readLimbs t.mem (Crypto.P256.ModPow.RISCV64.destination (inverseSite.calledState u)).base).value =
        referenceValue (initialModulus (inverseSite.calledState u))
          (initialBase (inverseSite.calledState u)) (initialExponent (inverseSite.calledState u)) ∧
      (∀ p, ¬ (Crypto.P256.ModPow.RISCV64.stack (inverseSite.calledState u)).Contains p →
        ¬ (Crypto.P256.ModPow.RISCV64.destination (inverseSite.calledState u)).Contains p → t.mem.cells p = u.mem.cells p) ∧
      PowerTrace s u events := by
  let entry := inverseSite.calledState u
  obtain ⟨head, call⟩ := h.geometry.linked_child_entry inverseSite past pc
  obtain ⟨child, view⟩ := h.power_admission (past.append head) call sp orderPtr modulo reduced one
  have equivalent : OctetAgreement child.cpu entry := view ▸ view_octets _ _
  obtain ⟨t, ran, agrees⟩ := replay_transport child.execution equivalent (view ▸ view_rights _ _)
  have imageBase : powerBase s = (liftImages s.pc).address .power := by
    change s.pc + 0x10b0#64 = s.pc + 0x750#64 + 0x960#64
    rw [BitVec.add_assoc]
    rfl
  have mapped : Replay (Crypto.P256.ModPow.RISCV64.imagesAt ((liftImages s.pc).address .power))
      entry child.trace t := by
    rw [← imageBase]
    exact ran
  have native := lift_replay (lift_power_replay (base := s.pc + 0x750#64) mapped)
  have keep (i : Fin 13) : t.reg (frameSlot i.val).register = entry.reg (frameSlot i.val).register :=
    ((agreed_reg agrees _).symm.trans (child.restored.2.2 i)).trans (agreed_reg equivalent _)
  have result := (congrArg Words.value (limbs_octets agrees.memory (Crypto.P256.ModPow.RISCV64.destination child.cpu).base)).symm.trans
    (power_value child)
  have target : (Crypto.P256.ModPow.RISCV64.destination child.cpu).base = (Crypto.P256.ModPow.RISCV64.destination entry).base := agreed_reg equivalent 10
  have modulusEq : initialModulus child.cpu = initialModulus entry := by
    change (readLimbs child.cpu.mem (child.cpu.reg 13)).value = (readLimbs entry.mem (entry.reg 13)).value
    rw [limbs_octets equivalent.memory, agreed_reg equivalent]
  have baseEq : initialBase child.cpu = initialBase entry := by
    change (readLimbs child.cpu.mem (child.cpu.reg 11)).value = (readLimbs entry.mem (entry.reg 11)).value
    rw [limbs_octets equivalent.memory, agreed_reg equivalent]
  have expEq : initialExponent child.cpu = initialExponent entry := by
    change (readLimbs child.cpu.mem (child.cpu.reg 12)).value = (readLimbs entry.mem (entry.reg 12)).value
    rw [limbs_octets equivalent.memory, agreed_reg equivalent]
  rw [target, modulusEq, baseEq, expEq] at result
  refine ⟨t, observations inverseSite.path u ++ child.trace, head.append native, ?_, ?_, ?_, keep, result, ?_, ⟨child, equivalent, expEq, rfl⟩⟩
  · exact agrees.pc.symm.trans (child.restored.2.1.trans ((agreed_reg equivalent 1).trans call.link))
  · exact (agreed_reg agrees 2).symm.trans (child.restored.1.trans ((agreed_reg equivalent 2).trans call.stack))
  · rw [List.length_append]
    exact Nat.add_le_add_left child.verify_trace_bound _
  · intro p awayStack awayOut
    have unchanged := replay_frame native p (fun step member access seen writes => by
      have allowed := child.execution.borrowed_accesses child.permissions step member access seen
      have owned := allowed.2.1 p (write_event writes)
      rw [view] at owned
      exact owned.elim awayStack awayOut)
    exact unchanged.trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) call.memory)

end Discv5.Imported.Secp256k1Verify.RISCV64
