import ImportedProofs.Secp256k1Decompress.RISCV64.Accept
import ImportedProofs.Secp256k1Decompress.RISCV64.Control
import ImportedProofs.Secp256k1PointAffine.RISCV64.Transport

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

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
  shared p := (linked s).Contains p ∨ (source s).Contains p
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

noncomputable def borrowedView (s : CPU) : CPU := scopedView (scope s) s

structure CallableEntry (s : CPU) : Prop where
  geometry : Entry s
  fetch : ∀ r, s.mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true
  constants : LiftTable s
  inverseExponent : (readLimbs s.mem (s.pc + 0x2b18#64)).value = Secp256k1PointAffine.inverseExponent

theorem CallableEntry.lift_fetch {s : CPU} (h : CallableEntry s) (r : Secp256k1LiftX.RISCV64.Routine) :
    s.mem.canExec (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x1960#64) r).base
      (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x1960#64) r).bytes = true := h.fetch (.lift r)

theorem CallableEntry.affine_fetch {s : CPU} (h : CallableEntry s) (r : Secp256k1PointAffine.RISCV64.Image) :
    s.mem.canExec (Secp256k1PointAffine.RISCV64.codeRegion (s.pc + 0x2220#64) r).base
      (Secp256k1PointAffine.RISCV64.codeRegion (s.pc + 0x2220#64) r).bytes = true := h.fetch (.affine r)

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
  have read (p : Addr) (hit : (source s).Contains p) : (borrowedView s).mem.canRead p 1 = true := by
    have held : (scope s).protected p := .inl (.inr hit)
    change (scopedView (scope s) s).mem.canRead p 1 = true
    simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      view_perm, view_lazy, scopedPerm, held]
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Perm.r] using h.inputRead p hit
  refine ⟨⟨view_loaded h.loaded, execute, h.room, h.aligned,
    view_readable h.stackRead (fun _ hit => .inr (.inl hit)), view_writable h.stackWrite (fun _ hit => .inl hit),
    h.inputValid, read, view_readable h.imageRead (fun _ hit => .inl (.inl hit)), h.stackImage, h.outputImage,
    h.outLink, h.linkEven, view_writable h.outputWrite (fun _ hit => .inr hit), h.stackInput, h.stackOutput,
    h.outputInput⟩, f, ?_, ?_⟩
  · have same := (view_octets (scope s) s).memory
    exact ⟨(congrArg (·.value) (limbs_octets same _)).trans c.constants.modulus,
      (congrArg BitVec.toNat (same.read64 _)).trans c.constants.inverse,
      (congrArg (·.value) (limbs_octets same _)).trans c.constants.r2,
      (congrArg (·.value) (limbs_octets same _)).trans c.constants.seven,
      (congrArg (·.value) (limbs_octets same _)).trans c.constants.one,
      (congrArg (·.value) (limbs_octets same _)).trans c.constants.exponent⟩
  · exact (congrArg (·.value) (limbs_octets (view_octets (scope s) s).memory _)).trans c.inverseExponent

def outputAt (s t : CPU) : List UInt8 :=
  coordinateAt t.mem (destination s).base ++ coordinateAt t.mem ((destination s).base + 32#64)

structure Result (s out : CPU) : Prop where
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r
  status : out.reg 10 = BitVec.ofNat 64 (status (reference (inputTag s) (inputX s)))
  frame : ∀ p, (scope s).protected p → ¬ (stack s).Contains p → ¬ (destination s).Contains p →
    out.mem.cells p = s.mem.cells p
  result : match reference (inputTag s) (inputX s) with
    | none => ∀ p, (destination s).Contains p → out.mem.read8 p = s.mem.read8 p
    | some bytes => outputAt s out = bytes

theorem CallableEntry.serial_work {s : CPU} (h : CallableEntry s) :
    ∃ out steps, Replay (images s.pc) s steps out ∧ Result s out ∧ steps.length ≤ stepBound := by
  cases valid : liftX (inputTag s) (inputX s) with
  | none =>
    obtain ⟨out, events, path, done, cost, _⟩ := h.geometry.rejected_call h.constants h.lift_fetch valid
    refine ⟨out, events, path, ⟨done.pc, done.sp, done.registers, platform_registers path h.geometry.loaded, ?_, (fun p _ away _ => done.frame p away), ?_⟩, ?_⟩
    · rw [reference, valid]
      exact done.status
    · rw [reference, valid]
      exact fun p hit => read8_of_cell p (done.frame p (fun stack => h.geometry.stackOutput p ⟨stack, hit⟩))
    · unfold stepBound
      omega
  | some point =>
    obtain ⟨out, events, path, done, cost, _⟩ :=
      h.geometry.accept h.constants h.inverseExponent h.lift_fetch h.affine_fetch valid
    refine ⟨out, events, path, ⟨done.pc, done.sp, done.registers, platform_registers path h.geometry.loaded, ?_, (fun p _ away dst => done.frame p away dst), ?_⟩, cost⟩
    · rw [reference, valid]
      exact done.status
    · rw [reference, valid]
      exact done.result

private theorem output_agrees {s out next : CPU}
    (same : ∀ p, (destination s).Contains p → out.mem.read8 p = next.mem.read8 p)
    (valid : (destination s).Valid) : outputAt s out = outputAt s next := by
  have word (off : Nat) (fit : off + 32 ≤ 64) :
      coordinateAt out.mem ((destination s).base + BitVec.ofNat 64 off) =
        coordinateAt next.mem ((destination s).base + BitVec.ofNat 64 off) := by
    unfold coordinateAt
    congr 1
    funext i
    apply congrArg UInt8.ofBitVec
    apply same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid _
      (by change _ < 64; have := i.isLt; omega)
  unfold outputAt
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  rw [low, word 32 (by decide)]

theorem CallableEntry.serial {s : CPU} (c : CallableEntry s) :
    ∃ out steps, Replay (images s.pc) s steps out ∧ Result s out ∧ steps.length ≤ stepBound ∧
      ∀ e ∈ steps, ∀ a ∈ e, CallAccess (scope s) (memoryEvent a) := by
  obtain ⟨thin, steps, serial, result, cost⟩ := c.in_view.serial_work
  have loan := serial.borrowed_accesses (view_scoped (scope s) s)
  obtain ⟨out, actual, agrees⟩ := replay_transport serial (view_octets (scope s) s) (view_rights (scope s) s)
  have reg (r : Reg) : out.reg r = thin.reg r :=
    congrArg (fun gprs => (CPU.mk 0 gprs out.mem).reg r) agrees.registers.symm
  refine ⟨out, steps, actual, ⟨agrees.pc.symm.trans result.pc, (reg _).trans result.sp,
    fun i => (reg _).trans (result.registers i), fun r reserved => (reg _).trans (result.platform r reserved),
    (reg _).trans result.status, ?_, ?_⟩, cost, loan⟩
  · intro p _ stack output
    apply replay_frame actual p
    intro group inTrace a inGroup writing
    exact ((loan group inTrace a inGroup).2.1 p (write_event writing)).elim stack output
  · have answer := result.result
    change (match reference (inputTag s) (inputX s) with
      | none => ∀ p, (destination s).Contains p → thin.mem.read8 p = s.mem.read8 p
      | some bytes => outputAt s thin = bytes) at answer
    cases eq : reference (inputTag s) (inputX s) with
    | none =>
      rw [eq] at answer
      exact fun p hit => (agrees.memory p).symm.trans (answer p hit)
    | some bytes =>
      rw [eq] at answer
      exact (output_agrees (fun p _ => (agrees.memory p).symm) c.geometry.outputWrite.extent).trans answer

theorem CallableEntry.peer_result {s out actual : CPU} (c : CallableEntry s) (result : Result s out)
    (same : BorrowAgreement (scope s).protected out actual) : Result s actual := by
  have reg (r : Reg) : actual.reg r = out.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨same.pc.symm.trans result.pc, (reg _).trans result.sp,
    fun i => (reg _).trans (result.registers i), fun r keep => (reg _).trans (result.platform r keep),
    (reg _).trans result.status,
    (fun p held offStack offDst => (same.memory p held).symm.trans (result.frame p held offStack offDst)), ?_⟩
  have mem (p : Addr) (hit : (destination s).Contains p) : actual.mem.read8 p = out.mem.read8 p :=
    read8_of_cell p (same.memory p (.inr (.inr hit))).symm
  have answer := result.result
  cases eq : reference (inputTag s) (inputX s) with
  | none =>
    rw [eq] at answer
    exact fun p hit => (mem p hit).trans (answer p hit)
  | some bytes =>
    rw [eq] at answer
    exact (output_agrees mem c.geometry.outputWrite.extent).trans answer

end Discv5.Imported.Secp256k1Decompress.RISCV64
