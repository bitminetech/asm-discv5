import ImportedProofs.Secp256k1PointAffine.ARM64.Entry
import ImportedProofs.Secp256k1PointAffine.ARM64.PowerEffect

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords writeWords_outside)

def saveRegion (s : Arm64.State) : Region := ⟨s.sp - 96#64, 96⟩
def oneRegion (s : Arm64.State) : Region := ⟨oneAddress s, 32⟩

theorem entry_materializes_one (s : Arm64.State) (grants : EntryGrants s) :
    readLimbs (entryState s).mem (oneAddress s) = oneWords := by
  rw [(entry_effect s grants).memory, Crypto.P256.ModPow.ARM64.limbs_written]

attribute [local irreducible] entryState


set_option maxHeartbeats 1200000 in
theorem entry_frame (s : Arm64.State) (grants : EntryGrants s) (p : Word)
    (saveValid : (saveRegion s).Valid) (oneValid : (oneRegion s).Valid)
    (outsideSave : ¬ (saveRegion s).Contains p) (outsideOne : ¬ (oneRegion s).Contains p) :
    (entryState s).mem.cells p = s.mem.cells p := by
  have kept : (writeLimbs (frameMem s 96#64) (oneAddress s) oneWords).cells p =
      (frameMem s 96#64).cells p :=
    Crypto.P256.ModPow.ARM64.cells_preserved (frameMem s 96#64) (oneRegion s) oneWords
      p (Nat.le_refl 32) oneValid outsideOne
  have fits : 8 * 12 ≤ (p - (saveRegion s).base).toNat :=
    (Nat.le_refl 96 : 8 * 12 ≤ (saveRegion s).bytes).trans (caller_outside_delta _ saveValid p outsideSave)
  have saved : (frameMem s 96#64).cells p = s.mem.cells p :=
    writeWords_outside s.mem (s.sp - 96#64) (fun i => s.readReg64 (savedRegister i)) 12 p fits
  calc
    _ = (writeLimbs (frameMem s 96#64) (oneAddress s) oneWords).cells p :=
      congrArg (fun m : Arm64.Memory => m.cells p) (entry_effect s grants).memory
    _ = (frameMem s 96#64).cells p := kept
    _ = _ := saved

theorem entry_keeps_words (s : Arm64.State) (grants : EntryGrants s) (r : Region) (off : Nat)
    (saveValid : (saveRegion s).Valid) (oneValid : (oneRegion s).Valid) (valid : r.Valid)
    (saveSeparate : (saveRegion s).Disjoint r) (oneSeparate : (oneRegion s).Disjoint r)
    (fits : off + 32 ≤ r.bytes) :
    readLimbs (entryState s).mem (r.base + BitVec.ofNat 64 off) =
      readLimbs s.mem (r.base + BitVec.ofNat 64 off) := by
  apply readLimbs_octets_eq
  intro j inside
  have member := caller_region_contains_offset r valid (off + j) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at member
  have outsideSave := fun h => saveSeparate _ ⟨h, member⟩
  have outsideOne := fun h => oneSeparate _ ⟨h, member⟩
  exact read8_of_cell _ (entry_frame s grants _ saveValid oneValid outsideSave outsideOne)

end Discv5.Imported.Secp256k1PointAffine.ARM64
