import ImportedProofs.Secp256k1ECDH.ARM64.Exit

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Word)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion
  stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem savedRegister writeWords_canRead
  writeWords_word read64_eq_of_cells)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.ARM64 (wrapperScope)

attribute [local irreducible] runDecoded

def spilled (s : State) := stackRegion s.sp 96

theorem spilled_slice (s : State) : spilled s = regionSlice (stack s) 1216 96 :=
  (stackRegion_slice s.sp 1312 1216 96 (by decide)).symm

theorem Entry.spillInside {s : State} (h : Entry s) (p : Word) (inside : (spilled s).Contains p) :
    (stack s).Contains p :=
  regionSlice_inside _ 1216 96 h.stackGrant.toReadable.valid (by change 1216 + 96 ≤ 1312; decide)
    p (spilled_slice s ▸ inside)

theorem Entry.liftAvoidsSaved {s : State} (h : Entry s) (p : Word) (inside : (spilled s).Contains p) :
    ¬ (wrapperScope (liftState s)).exclusive p := by
  intro hit
  have hs := spilled_slice s ▸ inside
  rcases h.liftScope p hit with frame | slot
  · exact regionSlices_disjoint _ 480 448 1216 96 h.stackGrant.toReadable.valid
      (by decide) (by change 1216 + 96 ≤ 1312; decide) p ⟨frame, hs⟩
  · exact regionSlices_disjoint _ 960 96 1216 96 h.stackGrant.toReadable.valid
      (by decide) (by change 1216 + 96 ≤ 1312; decide) p ⟨slot, hs⟩

theorem Entry.liftAvoidsOutsideStack {s : State} (h : Entry s) (p : Word)
    (outside : ¬ (stack s).Contains p) : ¬ (wrapperScope (liftState s)).exclusive p := by
  intro hit
  apply outside
  rcases h.liftScope p hit with frame | slot
  · exact regionSlice_inside _ 480 448 h.stackGrant.toReadable.valid
      (by change 480 + 448 ≤ 1312; decide) p frame
  · exact regionSlice_inside _ 960 96 h.stackGrant.toReadable.valid
      (by change 960 + 96 ≤ 1312; decide) p slot

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem Entry.restoreSpills {s t : State} (h : Entry s)
    (sameSP : t.sp = s.sp - 384#64)
    (sameCells : ∀ p, (spilled s).Contains p → t.mem.cells p = (frameMem s 96#64).cells p) :
    ExitAccess t ∧ ∀ i : Fin 12, t.mem.read64
      (t.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  have region : (spilled s).Valid := stackRegion_valid _ _ (by have := h.stackSize; omega)
  have ptr : t.sp + 288#64 = (spilled s).base := by
    rw [sameSP]
    change s.sp - 384#64 + 288#64 = s.sp - 96#64
    bv_omega
  have readFrame i (fits : i + 8 ≤ 96) :
      (frameMem s 96#64).canRead ((spilled s).base + BitVec.ofNat 64 i) 8 = true :=
    writeWords_canRead _ _ _ _ _ _
      (caller_region_read _ _ region (fun p hp => h.stackGrant.toReadable.bytes p (h.spillInside p hp))
        i 8 fits)
  have kept (i j : Nat) (hi : i + 8 ≤ 96) (hj : j < 8) :
      t.mem.cells ((spilled s).base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
        (frameMem s 96#64).cells ((spilled s).base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    apply sameCells
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ region _ (by change i + j < 96; omega)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ptr]
    exact h.saveAccess.frameAligned
  · intro i
    rw [ptr, canRead_cells_eq _ _ _ _ (fun j hj => kept (8 * i.val) j (by have := i.isLt; omega) hj)]
    exact readFrame _ (by have := i.isLt; omega)
  · intro i
    rw [ptr]
    trans (frameMem s 96#64).read64 ((spilled s).base + BitVec.ofNat 64 (8 * i.val))
    · apply read64_eq_of_cells
      intro j
      exact kept (8 * i.val) j.val (by have := i.isLt; omega) j.isLt
    · exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem ValidationTrace.frame {s t : State} {events} (trace : ValidationTrace s t events) :
    ∀ p, ¬ (wrapperScope (liftState s)).exclusive p →
    t.mem.cells p = (frameMem s 96#64).cells p := by
  cases trace with
  | invalidPeer _ ready => exact ready.frame
  | scalar _ _ _ checked => exact checked.frame

end Discv5.Imported.Secp256k1ECDH.ARM64
