import ImportedProofs.Secp256k1Verify.RISCV64.Reject
import ImportedProofs.Secp256k1Verify.RISCV64.Control
import ImportedProofs.Secp256k1PointAffine.RISCV64.Transport

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Secp256k1LiftX (liftX)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (scopedView view_octets view_scoped view_rights view_loaded view_readable view_writable view_executable
    view_perm view_lazy scopedPerm limbs_octets replay_transport replay_frame write_event)

def scope (s : CPU) : BorrowScope where
  shared p := (linked s).Contains p ∨ (source s).Contains p ∨ (hash s).Contains p ∨ (signature s).Contains p
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

noncomputable def borrowedView (s : CPU) : CPU := scopedView (scope s) s

structure CallableEntry (s : CPU) : Prop where
  geometry : Entry s
  fetch : ∀ r, s.mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true
  constants : LiftTable s

theorem CallableEntry.lift_fetch {s : CPU} (h : CallableEntry s) (r : Secp256k1LiftX.RISCV64.Routine) :
    s.mem.canExec (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x750#64) r).base
      (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x750#64) r).bytes = true := h.fetch (.lift r)

theorem CallableEntry.in_view {s : CPU} (c : CallableEntry s) : CallableEntry (borrowedView s) := by
  classical
  have h := c.geometry
  have f (r : Image) : (borrowedView s).mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true := by
    apply view_executable (c.fetch r)
    intro i hi
    exact .inl (.inl (h.code_within r i hi))
  have execute r : Crypto.Poly1305.RISCV64.CodeGrants ((images s.pc).bytes r)
      ((images s.pc).address r) (borrowedView s) := by
    refine ⟨(h.executable r).align, ?_⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (allPerm_true_iff _ _ _ _).mp (f r) i (by
      change i < byteLength ((images s.pc).bytes r) + 2
      omega)
  have read (p : Addr) (held : (scope s).protected p) (grant : s.mem.canRead p 1 = true) : (borrowedView s).mem.canRead p 1 = true := by
    change (scopedView (scope s) s).mem.canRead p 1 = true
    simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      view_perm, view_lazy, scopedPerm, held]
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Perm.r] using grant
  refine ⟨⟨view_loaded h.loaded, execute, h.room, h.aligned,
    view_readable h.stackRead (fun _ hit => .inr (.inl hit)), view_writable h.stackWrite (fun _ hit => .inl hit),
    h.inputValid, (fun p hit => read p (.inl (.inr (.inl hit))) (h.inputRead p hit)),
    h.hashValid, (fun p hit => read p (.inl (.inr (.inr (.inl hit)))) (h.hashRead p hit)),
    h.signatureValid, (fun p hit => read p (.inl (.inr (.inr (.inr hit)))) (h.signatureRead p hit)),
    view_readable h.imageRead (fun _ hit => .inl (.inl hit)), h.stackImage, h.outputImage,
    h.outLink, h.linkEven, view_writable h.outputWrite (fun _ hit => .inr hit), h.stackInput, h.stackHash, h.stackSignature, h.stackOutput,
    h.outputInput, h.outputHash, h.outputSignature⟩, f, ?_⟩
  · have same := (view_octets (scope s) s).memory
    exact ⟨(congrArg (·.value) (limbs_octets same _)).trans c.constants.modulus,
      (congrArg BitVec.toNat (same.read64 _)).trans c.constants.inverse,
      (congrArg (·.value) (limbs_octets same _)).trans c.constants.r2,
      (congrArg (·.value) (limbs_octets same _)).trans c.constants.seven,
      (congrArg (·.value) (limbs_octets same _)).trans c.constants.one,
      (congrArg (·.value) (limbs_octets same _)).trans c.constants.exponent⟩
theorem CallableEntry.reject_serial {s : CPU} (c : CallableEntry s)
    (invalid : liftX (inputTag s) (inputX s) = none) :
    ∃ out steps, Replay (images s.pc) s steps out ∧ out.pc = s.reg 1 ∧
      out.reg 2 = s.reg 2 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) ∧
      out.reg 10 = 5#64 ∧ (∀ p, ¬ (stack s).Contains p → out.mem.read8 p = s.mem.read8 p) ∧
      steps.length ≤ Secp256k1LiftX.RISCV64.stepBound + 39 ∧
      ∀ e ∈ steps, ∀ a ∈ e, CallAccess (scope s) (memoryEvent a) := by
  have cv := c.in_view
  have agreement := view_octets (scope s) s
  have same : liftX (inputTag (borrowedView s)) (inputX (borrowedView s)) =
      liftX (inputTag s) (inputX s) := rfl
  obtain ⟨thin, events, serial, result, cost, _⟩ :=
    cv.geometry.rejected_call cv.constants cv.lift_fetch (same.trans invalid)
  have loan := serial.borrowed_accesses (view_scoped (scope s) s)
  obtain ⟨out, actual, agrees⟩ := replay_transport serial agreement (view_rights (scope s) s)
  have reg (r : Reg) : out.reg r = thin.reg r :=
    congrArg (fun gprs => (CPU.mk 0 gprs out.mem).reg r) agrees.registers.symm
  refine ⟨out, events, actual, agrees.pc.symm.trans result.pc, (reg _).trans result.sp,
    (fun i => (reg _).trans (result.registers i)), (reg _).trans result.status, ?_, cost, loan⟩
  intro p outside
  exact (agrees.memory p).symm.trans ((read8_of_cell p (result.frame p outside)).trans (agreement.memory p))

end Discv5.Imported.Secp256k1Verify.RISCV64
