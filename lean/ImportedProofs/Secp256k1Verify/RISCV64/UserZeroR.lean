import ImportedProofs.Secp256k1Verify.RISCV64.RZeroReject
import ImportedProofs.Secp256k1Verify.RISCV64.UserReject

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg memoryEvent read64_same)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.Kzg.FrFromDigest (digestWords)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (view_octets view_scoped view_rights replay_transport)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.RISCV64 (stepBound)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

theorem CallableEntry.zero_r_serial {s : CPU} (c : CallableEntry s)
    (valid : liftX (inputTag s) (inputX s) ≠ none)
    (zero : (digestWords s.mem (s.reg 12)).value = 0) :
    ∃ out events, Replay (images s.pc) s events out ∧ out.pc = s.reg 1 ∧
      out.reg 10 = 0#64 ∧ out.reg 2 = s.reg 2 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) ∧
      out.mem.read64 (s.reg 13) = 0#64 ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (destination s).Contains p → out.mem.read8 p = s.mem.read8 p) ∧
      events.length ≤ stepBound + 194 ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope s) (memoryEvent a) := by
  have cv := c.in_view
  have agreement := view_octets (scope s) s
  obtain ⟨_, thin, events, _, serial, result, value, frame, cost⟩ :=
    cv.geometry.reject_zero_r cv.constants cv.lift_fetch valid zero
  have loan := serial.borrowed_accesses (view_scoped (scope s) s)
  obtain ⟨out, actual, agrees⟩ := replay_transport serial agreement (view_rights (scope s) s)
  have reg (r : Reg) : out.reg r = thin.reg r :=
    congrArg (fun gprs => (CPU.mk 0 gprs out.mem).reg r) agrees.registers.symm
  have sameWord : out.mem.read64 (s.reg 13) = thin.mem.read64 (s.reg 13) := by
    have sameOctet (p : Addr) : out.mem.read8 p = thin.mem.read8 p := (agrees.memory p).symm
    simp only [Arm64.Memory.read64, sameOctet]
  refine ⟨out, events, actual, agrees.pc.symm.trans result.pc, (reg _).trans result.status,
    (reg _).trans result.stack, (fun i => (reg _).trans (result.registers i)),
    sameWord.trans value, ?_, cost, loan⟩
  intro p outsideStack outsideOutput
  exact (agrees.memory p).symm.trans ((read8_of_cell p (frame p outsideStack outsideOutput)).trans (agreement.memory p))

theorem Call.zero_r_in_user {base : Addr} (c : Call base) (env : Environment c)
    (valid : liftX (inputTag c.cpu) (inputX c.cpu) ≠ none)
    (zero : (digestWords c.cpu.mem (c.cpu.reg 12)).value = 0) :
    ∃ events out, NativeRun c env events out ∧ out.reg 10 = 0#64 ∧ out.reg 2 = c.cpu.reg 2 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
      out.mem.read64 (c.cpu.reg 13) = 0#64 ∧
      (∀ p, (scope c.cpu).protected p → ¬ (stack c.cpu).Contains p → ¬ (destination c.cpu).Contains p →
        out.mem.read8 p = c.cpu.mem.read8 p) ∧
      events.length ≤ stepBound + 194 ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ granule ∈ Discv5.Reseed.RISCV64.nativeObservation a,
        CallAccess (scope c.cpu) (memoryEvent granule) := by
  obtain ⟨serial, events, path, pc, status, sp, saved, output, frame, budget, access⟩ :=
    c.entry.zero_r_serial valid zero
  obtain ⟨out, run, agreement, granules⟩ := c.run_user env path pc access
  have reg (r : Reg) : out.reg r = serial.reg r :=
    congrArg (fun gprs => (CPU.mk 0 gprs out.mem).reg r) agreement.registers.symm
  have word : out.mem.read64 (c.cpu.reg 13) = serial.mem.read64 (c.cpu.reg 13) := by
    apply read64_same
    intro i
    have inside := caller_region_contains_offset (destination c.cpu) c.entry.geometry.outputWrite.extent
      i.val (by exact i.isLt)
    exact (agreement.memory _ (.inr (.inr inside))).symm
  exact ⟨events, out, run, (reg _).trans status, (reg _).trans sp, (fun i => (reg _).trans (saved i)),
    word.trans output, (fun p held outsideStack outsideOutput =>
      (read8_of_cell p (agreement.memory p held)).symm.trans (frame p outsideStack outsideOutput)), budget, granules⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
