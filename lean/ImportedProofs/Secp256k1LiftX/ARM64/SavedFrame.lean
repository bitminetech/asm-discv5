import ImportedProofs.Secp256k1LiftX.ARM64.EntryResources
import ImportedProofs.Secp256k1LiftX.ARM64.RootPath

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_inside stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word writeWords_canRead read64_eq_of_cells)
open Crypto.P256.ModPow.ARM64 (cells_preserved)

theorem opened_saves {s : State} (c : LiftEntry s) (opened : BodyStarted s) :
    SavedEntry s (readyToEncode s) := by
  have derived := c.entryGeometry.prefix
  have frameValid := stackRegion_valid s.sp 448 c.entryGeometry.stackSize
  have frameBase : (readyToEncode s).sp + 192#64 = (savedRegion s).base := by
    rw [opened.sp]
    change s.sp - 288#64 + 192#64 = s.sp - 96#64
    bv_omega
  have rawAddress : (LimbSlot.rawX.region s).base = s.sp - 288#64 := by
    exact congrArg Crypto.Baseline.Region.base
      (Crypto.HMACSHA256.stackRegion_slice s.sp 448 160 32 (by decide))
  have held (p : Word) (inside : (savedRegion s).Contains p) :
      (readyToEncode s).mem.cells p = (frameMem s 96#64).cells p := by
    rw [opened.memory, ← rawAddress]
    refine cells_preserved _ _ _ _ (by decide : 32 ≤ 32) (LimbSlot.rawX.valid (c.started opened)) ?_
    intro hit
    exact regionSlices_disjoint _ 160 32 352 96 frameValid (by decide)
      (by change _ ≤ 448; decide) p ⟨hit, (savedSlice s).symm ▸ inside⟩
  have live := c.entryGeometry.savedValid
  refine ⟨opened.sp, ⟨?_, ?_⟩, ?_⟩
  · rw [frameBase]
    exact derived.stackWrites.frameAligned
  · intro i
    rw [frameBase, opened.memory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (derived.stackReads i))
  · intro i
    rw [frameBase]
    have same : (readyToEncode s).mem.read64 ((savedRegion s).base + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem s 96#64).read64 ((savedRegion s).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      apply held
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ live _ (by
        change 8 * i.val + j.val < 96
        have := i.isLt
        have := j.isLt
        omega)
    exact same.trans (writeWords_word _ _ _ 12 _ i.isLt (by decide))

theorem SavedEntry.transport {initial before after : State} (saved : SavedEntry initial before)
    {events : List InstructionObservation} (run : LinkedExecution (images initial.pc) before events after)
    (sp : after.sp = before.sp) (valid : (savedRegion initial).Valid)
    (held : ∀ p, (savedRegion initial).Contains p → after.mem.cells p = before.mem.cells p) :
    SavedEntry initial after := by
  refine ⟨sp.trans saved.stack, ⟨?_, ?_⟩, ?_⟩
  · rw [sp]
    exact saved.access.aligned
  · intro i
    rw [sp]
    exact Discv5.MessageDecrypt.ARM64.LinkedExecution.keeps_read run _ _ (saved.access.readable i)
  · intro i
    rw [sp, ← saved.values i]
    apply read64_eq_of_cells
    intro j
    have base : before.sp + 192#64 = (savedRegion initial).base := by
      rw [saved.stack]
      change initial.sp - 288#64 + 192#64 = initial.sp - 96#64
      bv_omega
    apply held
    rw [base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by
      change 8 * i.val + j.val < 96
      have := i.isLt
      have := j.isLt
      omega)

end Discv5.Imported.Secp256k1LiftX.ARM64
