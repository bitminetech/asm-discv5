import ImportedProofs.Secp256k1PointAffine.ARM64.FunctionalReplay
import ImportedProofs.Secp256k1PointMul.ARM64.Shared

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.Baseline (BorrowScope Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointAffine.ARM64 (WrapperEntry callImage callStack callInput callOutput fieldRecord exponentRecord
  inputAffine outputAffine)
open Secp256k1PointMul.ARM64 (view value_view view_reg view_mem view_sp view_pc restrict_byte_read
  restrict_byte_write code_view restricted_read64)

def affineScope (s : State) : BorrowScope where
  shared _ := True
  exclusive p := (callStack s).Contains p ∨ (callOutput s).Contains p

noncomputable def affineEntryView (s : State) : State := view (affineScope s) s

@[simp] theorem limbs_view (sc : BorrowScope) (s : State) (p : BitVec 64) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  simp only [readLimbs, view_mem, restricted_read64]

@[simp] theorem affine_input_view (s : State) : inputAffine (affineEntryView s) = inputAffine s := by
  simp only [inputAffine, affineEntryView, view_reg, limbs_view]

@[simp] theorem affine_output_view (s t : State) :
    outputAffine (affineEntryView s) (view (affineScope s) t) = outputAffine s t := by
  simp only [outputAffine, affineEntryView, view_reg, limbs_view]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem affine_admission_view {s : State} (h : WrapperEntry s) : WrapperEntry (affineEntryView s) := by
  let a := affineEntryView s
  have stk : callStack a = callStack s := rfl
  have img : callImage a = callImage s := rfl
  have ip : callInput a = callInput s := by simp only [a, affineEntryView, callInput, view_reg]
  have op : callOutput a = callOutput s := by simp only [a, affineEntryView, callOutput, view_reg]
  have field : fieldRecord a = fieldRecord s := by simp only [fieldRecord, img]
  have exponent : exponentRecord a = exponentRecord s := by simp only [exponentRecord, img]
  have rd (r : Region) (pre : Readable s.mem r) : Readable a.mem r :=
    ⟨pre.valid, fun p hp => restrict_byte_read (Or.inl trivial) (pre.bytes p hp)⟩
  have wr (r : Region) (pre : Writable s.mem r) (hold : ∀ p, r.Contains p → (affineScope s).exclusive p) :
      Writable a.mem r :=
    ⟨rd r pre.toReadable, fun p hp => restrict_byte_write (hold p hp) (pre.writes p hp)⟩
  refine {
    live := h.live
    wrapper := code_view h.wrapper (fun _ _ => Or.inl trivial)
    power := code_view h.power (fun _ _ => Or.inl trivial)
    multiplier := code_view h.multiplier (fun _ _ => Or.inl trivial)
    codeValid := h.codeValid
    stack := by rw [stk]; exact wr _ h.stack (fun _ hp => Or.inl hp)
    point := by rw [ip]; exact rd _ h.point
    output := by rw [op]; exact wr _ h.output (fun _ hp => Or.inr hp)
    field := by rw [field]; exact rd _ h.field
    exponent := by rw [exponent]; exact rd _ h.exponent
    stackSize := h.stackSize
    stackAligned := h.stackAligned
    xyAligned := by simpa only [affineEntryView, view_reg] using h.xyAligned
    pointAligned := by simpa only [affineEntryView, view_reg] using h.pointAligned
    baseAligned := h.baseAligned
    linkAligned := by simpa only [affineEntryView, view_reg] using h.linkAligned
    stackPoint := by rw [stk, ip]; exact h.stackPoint
    stackOutput := by rw [stk, op]; exact h.stackOutput
    stackCode := h.stackCode
    outputPoint := by rw [op, ip]; exact h.outputPoint
    outputCode := by rw [op, img]; exact h.outputCode
    fieldValue := by rw [field]; simpa only [affineEntryView, limbs_view] using h.fieldValue
    n0Value := by rw [field]; simpa only [affineEntryView, view_mem, restricted_read64] using h.n0Value
    montOne := by rw [field]; simpa only [affineEntryView, limbs_view] using h.montOne
    exponentValue := by rw [exponent]; simpa only [affineEntryView, limbs_view] using h.exponentValue
    xReduced := by rw [ip]; simpa only [affineEntryView, limbs_view] using h.xReduced
    yReduced := by rw [ip]; simpa only [affineEntryView, limbs_view] using h.yReduced
    zReduced := by rw [ip]; simpa only [affineEntryView, limbs_view] using h.zReduced
  }

end Discv5.Imported.Secp256k1PublicKey.ARM64
