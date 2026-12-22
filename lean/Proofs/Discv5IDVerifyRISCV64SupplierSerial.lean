import Proofs.Discv5IDVerifyRISCV64SupplierResult

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_outside_delta)
set_option maxHeartbeats 5500000
set_option maxRecDepth 35000

open Crypto.Secp256k1.Verify (ClearRange Space Within work slotAt)
open Crypto.Secp256k1.Verify.RISCV64 (frame Initial framed framed_outside Launch liftStart localSP liftBase
  pointed_effect keyBuffer resultBuffer signatureBuffer messageBuffer)
open Crypto.Secp256k1
open Crypto.Secp256k1.LiftX.RISCV64 (stackBuffer outputBuffer inputBuffer modulusTable sevenTable exponentTable)
open Crypto.HMACSHA256 (regionSlices_disjoint)
attribute [local irreducible] liftStart framed

open Crypto.Secp256k1.Verify.RISCV64 (primePool Grants request ScalarContext Invocation)
open Crypto.Secp256k1.Sign (SourceTable order digest_kept)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1.Verify (NativeWindow OrderAt)
open Crypto.Secp256k1.Verify.RISCV64 (ImagesLoaded PointContext)

open Crypto.RISCV64 (BorrowAgreement memoryEvent)
open Crypto.Secp256k1.Verify.RISCV64 (VerifyPath VerifyResult Published expected PublicCall stepBound)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (read8_of_cell address_reconstruct)
open Crypto.Baseline (CallAccess)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (view_octets view_scoped view_rights replay_transport replay_frame write_event)
attribute [local irreducible] expected Verify.reference reference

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
    ∃ out events, Replay (images s.pc) s events out ∧ UserResult s out ∧
      events.length ≤ acceptedBound ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope s) (memoryEvent a) := by
  let limited := borrowedView s
  have entry := c.in_view.invocation curve.in_view
  have same : PublicCall limited limited := by constructor <;> rfl
  obtain ⟨thin,_,events,path,_⟩ := entry.paired entry same
  have view : expected (borrowedView s) = expected s := by unfold expected; rfl
  have post := c.in_view.publish curve.in_view path
  have serial := verifyPath path
  have loan := serial.borrowed_accesses (view_scoped (scope s) s)
  obtain ⟨out, actual, agrees⟩ := replay_transport serial (view_octets (scope s) s) (view_rights (scope s) s)
  have reg (r : Reg) : out.reg r = thin.reg r := by simp only [CPU.reg, agrees.registers]
  refine ⟨out,events,actual,⟨⟨agrees.pc.symm.trans post.pc,(reg _).trans post.stack,
    fun i => (reg _).trans (post.saved i),?_,?_,?_⟩,
    (reg _).trans (post.platform _ (.inl rfl)),(reg _).trans (post.platform _ (.inr rfl))⟩,
    path.bounded.2,loan⟩
  · have status : thin.reg 10 = Verify.status (expected s) := post.status.trans (congrArg _ view)
    rw [reg,status,value]
    cases expected s <;> rfl
  · intro p _ stack output
    apply read8_of_cell p
    apply replay_frame actual p
    intro group inTrace a inGroup writing
    exact ((loan group inTrace a inGroup).2.1 p (write_event writing)).elim stack output
  · unfold value
    cases eq : expected s with
    | none =>
      intro p hit
      have delta : (p - s.reg 13).toNat < 8 := by
        simp only [destination,Region.Contains] at hit
        bv_omega
      have cell := post.unchanged (view.trans eq) ⟨_,delta⟩
      change thin.mem.cells (s.reg 13 + BitVec.ofNat 64 (p - s.reg 13).toNat) =
        (borrowedView s).mem.cells (s.reg 13 + BitVec.ofNat 64 (p - s.reg 13).toNat) at cell
      rw [address_reconstruct] at cell
      exact (agrees.memory p).symm.trans ((read8_of_cell _ cell).trans ((view_octets (scope s) s).memory p))
    | some b =>
      exact (agrees.memory.read64 (s.reg 13)).symm.trans (post.result b (view.trans eq))

theorem CallableEntry.peer_result {s out actual : CPU} (c : CallableEntry s) (result : NativeResult s out)
    (same : BorrowAgreement (scope s).protected out actual) : NativeResult s actual := by
  have reg (r : Reg) : actual.reg r = out.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨same.pc.symm.trans result.pc, (reg _).trans result.sp, fun i => (reg _).trans (result.saved i),
    (reg _).trans result.status,
    (fun p held offStack offDst => (read8_of_cell p (same.memory p held)).symm.trans (result.frame p held offStack offDst)), ?_⟩
  have mem (p : Addr) (hit : (destination s).Contains p) : actual.mem.read8 p = out.mem.read8 p :=
    (read8_of_cell p (same.memory p (.inr (.inr hit)))).symm
  have answer := result.result
  cases eq : value s with
  | invalidKey =>
    rw [eq] at answer
    exact fun p hit => (mem p hit).trans (answer p hit)
  | checked value =>
    rw [eq] at answer
    exact (c.geometry.output_agrees mem).trans answer

end Discv5.IDVerify.Supplier.RISCV64
