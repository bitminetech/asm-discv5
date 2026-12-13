import ImportedProofs.Secp256k1LiftX.ARM64.FirstReturn

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_readable viewMemory_writable viewMemory_code readable_materialized)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

noncomputable def wrapperView (s : State) : State :=
  s.setMem (viewMemory (wrapperScope s) s.mem)

theorem wrapper_view_projection (s : State) : CPUProjection (wrapperView s) = CPUProjection s := by
  cases s
  rfl

private def routineOffset : Routine → Nat
  | .lift => 0
  | .arithmetic child => child.offset

private def routineBytes : Routine → Nat
  | .lift => 476
  | .arithmetic .pow => 216
  | .arithmetic .mul => 872
  | .arithmetic .add => 92
  | .arithmetic .sub => 88

theorem routine_extent (base : Word) (routine : Routine) :
    (⟨(images base routine).base, (images base routine).code.length⟩ : Region) =
      regionSlice (linkedRegion base) (routineOffset routine) (routineBytes routine) := by
  suffices baseAddr : (images base routine).base = base + BitVec.ofNat 64 (routineOffset routine) by
    suffices size : (images base routine).code.length = routineBytes routine by
      change (⟨(images base routine).base, (images base routine).code.length⟩ : Region) =
        ⟨base + BitVec.ofNat 64 (routineOffset routine), routineBytes routine⟩
      rw [baseAddr, size]
    cases routine with
    | lift =>
      change (images (0#64) .lift).code.length = routineBytes .lift
      decide +kernel
    | arithmetic child =>
      cases child with
      | mul =>
        change (images (0#64) (.arithmetic .mul)).code.length = routineBytes (.arithmetic .mul)
        decide +kernel
      | pow =>
        change (images (0#64) (.arithmetic .pow)).code.length = routineBytes (.arithmetic .pow)
        decide +kernel
      | add =>
        change (images (0#64) (.arithmetic .add)).code.length = routineBytes (.arithmetic .add)
        decide +kernel
      | sub =>
        change (images (0#64) (.arithmetic .sub)).code.length = routineBytes (.arithmetic .sub)
        decide +kernel
  cases routine with
  | lift => exact (BitVec.add_zero _).symm
  | arithmetic child =>
    cases child
    · exact mul_address base
    · rfl
    · rfl
    · rfl

theorem routine_held {s : State} (entry : LiftEntry s) (routine : Routine) (p : Word)
    (inside : (⟨(images s.pc routine).base, (images s.pc routine).code.length⟩ : Region).Contains p) :
    (wrapperScope s).protected p := by
  rw [routine_extent] at inside
  have fits : routineOffset routine + routineBytes routine ≤ (linkedRegion s.pc).bytes := by
    change _ ≤ exponentOffset + 32
    cases routine with
    | lift => decide +kernel
    | arithmetic child => cases child <;> decide +kernel
  exact .inl (.inl (regionSlice_inside _ _ _ entry.image.valid fits p inside))

theorem LiftEntry.wrapper_view {s : State} (entry : LiftEntry s) : LiftEntry (wrapperView s) := by
  have protectedIn (p : Word) (inInput : (inputRegion s).Contains p) : (wrapperScope s).protected p :=
    .inl (.inr inInput)
  have inputGrant : Readable s.mem (inputRegion s) :=
    ⟨entry.entryGeometry.inputValid, entry.entryGeometry.inputRead⟩
  have frameGrant : Writable s.mem (frameRegion s) :=
    ⟨⟨(Crypto.HMACSHA256.stackRegion_valid _ _ entry.entryGeometry.stackSize), entry.entryGeometry.stackRead⟩,
      entry.entryGeometry.stackWrite⟩
  have viewedFrame := viewMemory_writable (scope := wrapperScope s) frameGrant (fun _ hit => .inl hit)
  have code (routine : Routine) := viewMemory_code (entry.code routine) (routine_held entry routine)
  refine {
    entryGeometry := {
      live := entry.entryGeometry.live
      loaded := code .lift
      stackSize := entry.entryGeometry.stackSize
      stackAlignment := entry.entryGeometry.stackAlignment
      inputValid := entry.entryGeometry.inputValid
      inputSeparate := entry.entryGeometry.inputSeparate
      inputRead := (viewMemory_readable inputGrant protectedIn).bytes
      stackRead := viewedFrame.toReadable.bytes
      stackWrite := viewedFrame.writes }
    code := code
    image := viewMemory_readable entry.image (fun _ hit => .inl (.inl hit))
    points := viewMemory_writable entry.points (fun _ hit => .inr hit)
    stackImage := entry.stackImage
    pointImage := entry.pointImage
    stackPoint := entry.stackPoint
    imageAlignment := entry.imageAlignment
    modulus := entry.modulus
    inverse := entry.inverse
    one := entry.one
    r2 := entry.r2
    seven := entry.seven
    exponent := entry.exponent }

theorem LiftEntry.wrapper_materialized {s : State} (entry : LiftEntry s) (p : Word)
    (inside : (wrapperScope s).protected p) : s.mem.isLazyFree p = false := by
  rcases inside with (image | input) | (stack | output)
  · exact readable_materialized entry.image p image
  · exact readable_materialized ⟨entry.entryGeometry.inputValid, entry.entryGeometry.inputRead⟩ p input
  · exact readable_materialized ⟨Crypto.HMACSHA256.stackRegion_valid _ _ entry.entryGeometry.stackSize,
      entry.entryGeometry.stackRead⟩ p stack
  · exact readable_materialized entry.points.toReadable p output

end Discv5.Imported.Secp256k1LiftX.ARM64
