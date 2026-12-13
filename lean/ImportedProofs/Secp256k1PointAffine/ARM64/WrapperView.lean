import ImportedProofs.Secp256k1PointAffine.ARM64.ReturnABI

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_code viewMemory_readable viewMemory_writable
  viewMemory_scoped viewMemory_refines image_materialized readable_materialized)

private def imageRegion (code : Arm64.Program) : Region :=
  ⟨code.base, code.code.length⟩

def executionScope (s : Arm64.State) : BorrowScope where
  shared p :=
    (imageRegion (affineImage s.pc)).Contains p ∨
    (imageRegion (images s.pc .exponentiate)).Contains p ∨
    (imageRegion (images s.pc .multiply)).Contains p ∨
    (callInput s).Contains p ∨ (fieldRecord s).Contains p ∨ (exponentRecord s).Contains p
  exclusive p := (callStack s).Contains p ∨ (callOutput s).Contains p

noncomputable def wrapperView (s : Arm64.State) : Arm64.State :=
  s.setMem (viewMemory (executionScope s) s.mem)

theorem wrapperView_projection (s : Arm64.State) :
    CPUProjection (wrapperView s) = CPUProjection s := by
  cases s
  rfl

theorem wrapperView_input (s : Arm64.State) : inputAffine (wrapperView s) = inputAffine s := rfl

theorem wrapperView_scope (s : Arm64.State) : executionScope (wrapperView s) = executionScope s := rfl

theorem wrapperView_permissions (s : Arm64.State) :
    ScopedPermissions (executionScope s) (wrapperView s).mem := viewMemory_scoped _ _

theorem WrapperEntry.executionMaterialized {s : Arm64.State} (h : WrapperEntry s) (p : Word)
    (hit : (executionScope s).protected p) : s.mem.isLazyFree p = false := by
  rcases hit with (hw | hp | hm | hi | hf | he) | (hs | ho)
  · exact image_materialized h.wrapper p hw
  · exact image_materialized h.power p hp
  · exact image_materialized h.multiplier p hm
  · exact readable_materialized h.point p hi
  · exact readable_materialized h.field p hf
  · exact readable_materialized h.exponent p he
  · exact readable_materialized h.stack.toReadable p hs
  · exact readable_materialized h.output.toReadable p ho

theorem WrapperEntry.executionRefines {s : Arm64.State} (h : WrapperEntry s) :
    PermissionRefines (executionScope s).protected (wrapperView s).mem s.mem :=
  viewMemory_refines _ _ h.executionMaterialized

theorem WrapperEntry.view {s : Arm64.State} (h : WrapperEntry s) : WrapperEntry (wrapperView s) := by
  exact {
    live := h.live
    wrapper := viewMemory_code h.wrapper (fun _ hit => .inl (.inl hit))
    power := viewMemory_code h.power (fun _ hit => .inl (.inr (.inl hit)))
    multiplier := viewMemory_code h.multiplier (fun _ hit => .inl (.inr (.inr (.inl hit))))
    codeValid := h.codeValid
    stack := viewMemory_writable h.stack (fun _ hit => .inl hit)
    point := viewMemory_readable h.point (fun _ hit => .inl (.inr (.inr (.inr (.inl hit)))))
    output := viewMemory_writable h.output (fun _ hit => .inr hit)
    field := viewMemory_readable h.field (fun _ hit => .inl (.inr (.inr (.inr (.inr (.inl hit))))))
    exponent := viewMemory_readable h.exponent (fun _ hit => .inl (.inr (.inr (.inr (.inr (.inr hit))))))
    stackSize := h.stackSize
    stackAligned := h.stackAligned
    xyAligned := h.xyAligned
    pointAligned := h.pointAligned
    baseAligned := h.baseAligned
    linkAligned := h.linkAligned
    stackPoint := h.stackPoint
    stackOutput := h.stackOutput
    stackCode := h.stackCode
    outputPoint := h.outputPoint
    outputCode := h.outputCode
    fieldValue := h.fieldValue
    n0Value := h.n0Value
    montOne := h.montOne
    exponentValue := h.exponentValue
    xReduced := h.xReduced
    yReduced := h.yReduced
    zReduced := h.zReduced }

end Discv5.Imported.Secp256k1PointAffine.ARM64
