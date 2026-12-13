import ImportedProofs.Secp256k1PointAffine.ARM64.AfterPowerGeometry

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.ModPow.ARM64 (scopeAt stack destination modulusValue originalBase exponentInput)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Discv5.MessageDecrypt.ARM64 (viewMemory)

attribute [local irreducible] powerEntry

theorem WrapperEntry.afterPower_frame {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) (p : Word)
    (ownedByte : (scope s).protected p)
    (away : ¬ (regionSlice (callStack s) 0 192).Contains p) :
    first.out.mem.cells p = (powerEntry s).mem.cells p := by
  apply first.outcome.frame p ownedByte
  rw [h.prefix.admitted, powerView_scope]
  have geom := h.powerGeometry
  change ¬ ((Crypto.P256.ModPow.ARM64.stack (powerEntry s)).Contains p ∨ (destination (powerEntry s)).Contains p)
  rw [geom.stack, geom.output]
  intro hit
  have valid := h.stack.toReadable.valid
  have lower : ∀ p, (regionSlice (callStack s) 0 160).Contains p → (regionSlice (callStack s) 0 192).Contains p := by
    intro a atByte
    simp only [Region.Contains, regionSlice, show BitVec.ofNat 64 0 = 0 from rfl] at atByte ⊢
    omega
  have upper : ∀ p, (regionSlice (callStack s) 160 32).Contains p → (regionSlice (callStack s) 0 192).Contains p := by
    intro a atByte
    have inside := regionSlice_inside (callStack s) 160 32 valid (by change _ ≤ 320; decide) a atByte
    simp only [Region.Contains, regionSlice, show BitVec.ofNat 64 0 = 0 from rfl]
    change ((callStack s).base + 0#64).toNat ≤ a.toNat ∧
      a.toNat < ((callStack s).base + 0#64).toNat + 192
    rw [BitVec.add_zero]

    refine ⟨inside.1, ?_⟩
    change ((callStack s).base + 160#64).toNat ≤ a.toNat ∧
      a.toNat < ((callStack s).base + 160#64).toNat + 32 at atByte
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := valid; change (callStack s).base.toNat + 320 ≤ 2 ^ 64 at this; simp; omega)] at atByte
    have upperBound := atByte.2
    simp at upperBound
    omega
  exact away (hit.elim (lower p) (upper p))

theorem WrapperEntry.afterPower_read {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) (r : Region) (granted : Readable (powerEntry s).mem r)
    (owned : ∀ p, r.Contains p → (scope s).protected p)
    (away : (regionSlice (callStack s) 0 192).Disjoint r) : Readable first.out.mem r := by
  refine ⟨granted.valid, ?_⟩
  intro p hit
  rw [canRead_cells_eq _ _ _ _ (fun j hj => ?_)]
  · exact granted.bytes p hit
  · have zero : j = 0 := by omega
    subst j
    simp
    exact h.afterPower_frame first p (owned p hit) (fun m => away p ⟨m, hit⟩)

theorem WrapperEntry.afterPower_inverse {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) :
    Readable first.out.mem (CoordinateSlot.inverse.entryRegion s) := by
  have geom := h.powerGeometry
  have grant := h.powerArguments.outputAccess.toReadable
  refine ⟨?_, ?_⟩
  · change (regionSlice (callStack s) 160 32).Valid
    exact geom.output ▸ grant.valid
  · intro p hit
    have actualHit : (destination (powerEntry s)).Contains p := by
      rw [geom.output]
      exact hit
    have projected : (scopeAt (powBase s.pc) h.prefix.power.cpu).protected p := by
      rw [h.prefix.admitted, powerView_scope]
      exact .inr (.inr actualHit)
    have stable := first.outcome.memory.materialized p projected
    have perm := first.run.keeps_permissions p
    have before := h.stack.toReadable.bytes p
      (regionSlice_inside _ 160 32 h.stack.toReadable.valid (by change _ ≤ 320; decide) p hit)
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true] at before ⊢
    exact ⟨perm ▸ before.1, by rw [stable]; rfl⟩

theorem WrapperEntry.afterPower_write {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) (r : Region) (before : Writable s.mem r)
    (read : Readable first.out.mem r) : Writable first.out.mem r := by
  refine ⟨read, ?_⟩
  intro p hit
  have perm := first.run.keeps_permissions p
  simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, ← perm] using before.writes p hit

theorem WrapperEntry.afterPower_words {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) (r : Region) (off : Nat)
    (valid : r.Valid) (fits : off + 32 ≤ r.bytes)
    (owned : ∀ p, r.Contains p → (scope s).protected p)
    (away : (regionSlice (callStack s) 0 192).Disjoint (regionSlice r off 32)) :
    readLimbs first.out.mem (r.base + BitVec.ofNat 64 off) =
      readLimbs (powerEntry s).mem (r.base + BitVec.ofNat 64 off) := by
  apply readLimbs_octets_eq
  intro j inside
  have subValid := Crypto.HMACSHA256.regionSlice_valid r off 32 valid fits
  have hit := caller_region_contains_offset _ subValid j inside
  apply read8_of_cell
  exact h.afterPower_frame first _ (owned _ (regionSlice_inside _ _ _ valid fits _ hit))
    (fun place => away _ ⟨place, hit⟩)

end Discv5.Imported.Secp256k1PointAffine.ARM64
