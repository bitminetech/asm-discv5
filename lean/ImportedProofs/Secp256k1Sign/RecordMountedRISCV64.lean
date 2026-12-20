import ImportedProofs.Secp256k1Sign.RecordStable
import ImportedProofs.Secp256k1Sign.RecordSignLoaderRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.Sign (Within OutputArea)
open Crypto.Secp256k1.Sign.RISCV64 (frame privateStack localBase input messageBuffer resultBuffer CallerLayout)
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

open Crypto.Baseline (Authority)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign.RISCV64 (Initial primePool orderPool)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.ARM64.Imported (caller_region_read)
open Crypto.Secp256k1.Sign (SourceTable)
open Crypto.Secp256k1.Sign.RISCV64 (Loader ScalarContext MacImages destination SameImage halfOrder)


def signLocal (work : Address) := work - 112#64 - 1120#64

structure ImageState (work : Address) (s t : CPU) : Prop where
  outside : ∀ q, ¬storage work 2224 0 q → t.mem.cells q = s.mem.cells q
  perm : ∀ q, (Crypto.Secp256k1.Sign.work (signLocal work) 992).Contains q →
    t.mem.perm q = s.mem.perm q
  read : ∀ q, (Crypto.Secp256k1.Sign.work (signLocal work) 992).Contains q →
    s.mem.canRead q 1 = true → t.mem.canRead q 1 = true

structure Mounted (state work base : Address) (s : CPU) : Prop where
  grant : SignGrant state work base s
  separate : ∀ q, (literalRegion base).Contains q → ¬storage work 2224 0 q
  constants : SourceTable s.mem (primePool base)
  scalar : ∀ t, ImageState work s t → ScalarContext base (signLocal work) (primePool base + 104#64) t
  mac : ∀ t, ImageState work s t → MacImages (base + destination .mac) (signLocal work) t
  half : readLimbs s.mem (primePool base + 432#64) = halfOrder
  aligned : (primePool base).toNat % 8 = 0

variable {state work base : Address} {s t u : CPU}
    (pos : SignPosition state work t) (room : SignSpace state work 2224)
    (kept : RecordBuild.Stable work 2224 0 s.mem t.mem)

include pos in
theorem SignPosition.local_address : localBase t = signLocal work := by
  rw [localBase,pos.top,signLocal]

include pos room kept in
theorem SignPosition.image_state (same : SameImage t u) : ImageState work s u := by
  have far (q : Address) (off : ¬storage work 2224 0 q) :
      104 ≤ (q - (t.reg 2 - 112#64)).toNat := by
    have lower : 224 ≤ (q - (work - BitVec.ofNat 64 224)).toNat :=
      Nat.le_of_not_gt (fun hit => off (storage_slice room 224 (by decide) q hit))
    rw [pos.top]
    bv_omega
  have unchanged (q : Address) (hit : (Crypto.Secp256k1.Sign.work (signLocal work) 992).Contains q) :
      u.mem.cells q = t.mem.cells q := by
    apply same
    have low := room.available
    rw [pos.top]
    simp only [Crypto.Secp256k1.Sign.work,signLocal,Region.Contains] at hit
    bv_omega
  refine ⟨fun q off => (same q (far q off)).trans (kept.outside q off),?_,?_⟩
  · intro q hit
    rw [← kept.perm q]
    simp only [Arm64.Memory.perm,unchanged q hit]
  · intro q hit read
    have cells : Crypto.ARM64.Imported.CellsOnRange u.mem t.mem q 1 := by
      intro j hj
      have z : j = 0 := by omega
      simpa [z] using unchanged q hit
    rw [Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ cells]
    exact kept.readable _ _ read

variable (assets : Mounted state work base s)
include assets kept in
theorem Mounted.table : TableKept (primePool base) s.mem t.mem :=
  ⟨assets.grant.table.valid,fun q h => kept.outside _ (assets.separate q h)⟩

include assets kept in
theorem Mounted.grants : SignGrant state work base t := by
  have g := assets.grant
  have table : TableKept (primePool base) s.mem t.mem := assets.table kept
  have read {r : Region} (h : Readable s.mem r) : Readable t.mem r :=
    ⟨h.valid,fun q hit => kept.readable q 1 (h.read _ hit)⟩
  have write {r : Region} (h : Crypto.P256.PointLoad.ARM64.Writable s.mem r) :
      Crypto.P256.PointLoad.ARM64.Writable t.mem r :=
    ⟨h.valid,fun q hit => (kept.writes q 1).trans (h.write _ hit)⟩
  exact ⟨read g.lowerRead,write g.lowerWrite,read g.key,read g.bufferRead,write g.bufferWrite,
    read g.table,g.apart,g.upper,(table.word 104 (by decide)).trans g.order⟩

include assets kept pos room in
theorem Mounted.images : SignImages base t := by
  have table : TableKept (primePool base) s.mem t.mem := assets.table kept
  refine ⟨table.source assets.constants,?_,?_,(table.word 432 (by decide)).trans assets.half,assets.aligned⟩
  · rw [pos.local_address]
    exact fun u same => assets.scalar u (pos.image_state room kept same)
  · rw [pos.local_address]
    exact fun u same => assets.mac u (pos.image_state room kept same)

end Discv5.RecordBuild.RISCV64
