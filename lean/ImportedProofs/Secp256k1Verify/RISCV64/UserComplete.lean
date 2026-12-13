import ImportedProofs.Secp256k1Verify.RISCV64.Requirements

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (view_octets view_scoped view_rights replay_transport replay_frame write_event)
open Discv5.Reseed.RISCV64 (nativeObservation)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem Entry.output_agrees {s : CPU} (h : Entry s) {a b : Arm64.Memory}
    (same : ∀ p, (destination s).Contains p → a.read8 p = b.read8 p) :
    a.read64 (s.reg 13) = b.read64 (s.reg 13) := by
  have digit (i : Fin 8) : a.read8 (s.reg 13 + BitVec.ofNat 64 i.val) =
      b.read8 (s.reg 13 + BitVec.ofNat 64 i.val) :=
    same _ (caller_region_contains_offset (destination s) h.outputWrite.extent i.val i.isLt)
  unfold Arm64.Memory.read64
  rw [digit ⟨0, by decide⟩, digit ⟨1, by decide⟩, digit ⟨2, by decide⟩, digit ⟨3, by decide⟩,
    digit ⟨4, by decide⟩, digit ⟨5, by decide⟩, digit ⟨6, by decide⟩, digit ⟨7, by decide⟩]

theorem CallableEntry.serial_owned {s : CPU} (c : CallableEntry s) (curve : CurveConstants s) :
    ∃ out events, Replay (images s.pc) s events out ∧ NativeResult s out ∧
      events.length ≤ acceptedBound ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope s) (memoryEvent a) := by
  have viewCurve : CurveConstants (borrowedView s) :=
    ⟨curve.orderValue, curve.orderInverse, curve.orderOne, curve.orderR2, curve.orderExponent,
      curve.halfOrderValue, curve.gx, curve.gy, curve.fieldOne, curve.b3, curve.affineExponent,
      curve.fieldModulus, curve.fieldInverse, curve.fieldRadixSquare⟩
  obtain ⟨thin,events,serial,result,budget⟩ := c.in_view.serial viewCurve
  have loan := serial.borrowed_accesses (view_scoped (scope s) s)
  obtain ⟨out, actual, agrees⟩ := replay_transport serial (view_octets (scope s) s) (view_rights (scope s) s)
  have reg (r : Reg) : out.reg r = thin.reg r := by simp only [CPU.reg, agrees.registers]
  refine ⟨out,events,actual,⟨agrees.pc.symm.trans result.pc,(reg _).trans result.sp,
    fun i => (reg _).trans (result.saved i),(reg _).trans result.status,?_,?_⟩,budget,loan⟩
  · intro p _ stack output
    apply read8_of_cell p
    apply replay_frame actual p
    intro group inTrace a inGroup writing
    exact ((loan group inTrace a inGroup).2.1 p (write_event writing)).elim stack output
  · have answer := result.result
    change (match reference (nativeInput s) with
      | .invalidKey => ∀ p, (destination s).Contains p → thin.mem.read8 p = s.mem.read8 p
      | .checked valid => thin.mem.read64 (s.reg 13) = if valid then 1#64 else 0#64) at answer
    cases eq : reference (nativeInput s) with
    | invalidKey =>
      rw [eq] at answer
      exact fun p hit => (agrees.memory p).symm.trans (answer p hit)
    | checked value =>
      rw [eq] at answer
      exact (c.geometry.output_agrees (fun p _ => (agrees.memory p).symm)).trans answer

theorem CallableEntry.peer_result {s out actual : CPU} (c : CallableEntry s) (result : NativeResult s out)
    (same : BorrowAgreement (scope s).protected out actual) : NativeResult s actual := by
  have reg (r : Reg) : actual.reg r = out.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨same.pc.symm.trans result.pc, (reg _).trans result.sp, fun i => (reg _).trans (result.saved i),
    (reg _).trans result.status,
    (fun p held offStack offDst => (read8_of_cell p (same.memory p held)).symm.trans (result.frame p held offStack offDst)), ?_⟩
  have mem (p : Addr) (hit : (destination s).Contains p) : actual.mem.read8 p = out.mem.read8 p :=
    (read8_of_cell p (same.memory p (.inr (.inr hit)))).symm
  have answer := result.result
  cases eq : reference (nativeInput s) with
  | invalidKey =>
    rw [eq] at answer
    exact fun p hit => (mem p hit).trans (answer p hit)
  | checked value =>
    rw [eq] at answer
    exact (c.geometry.output_agrees mem).trans answer

theorem VerifyCall.completed {base : Addr} (c : VerifyCall base) (env : Environment c.toCall) :
    ∃ out events, NativeRun c.toCall env events out ∧ UserResult c.cpu out ∧
      events.length ≤ acceptedBound ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ g ∈ nativeObservation a, CallAccess (scope c.cpu) (memoryEvent g) := by
  obtain ⟨serial, events, path, effect, budget, access⟩ := c.entry.serial_owned c.constants
  obtain ⟨out, native, same, reports⟩ := c.toCall.run_user env path effect.pc access
  have orig (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨out, events, native, ⟨c.entry.peer_result effect same, ?_, ?_⟩, budget, reports⟩
  · exact (orig _).trans (platform_registers path c.entry.geometry.loaded _ (.inl rfl))
  · exact (orig _).trans (platform_registers path c.entry.geometry.loaded _ (.inr rfl))

end Discv5.Imported.Secp256k1Verify.RISCV64
