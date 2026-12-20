import Proofs.Discv5DeriveKeysRISCV64Return
import Proofs.Discv5DeriveKeysConstants
import Proofs.Discv5DeriveKeysRISCV64SupplierPlacement

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Discv5.DeriveKeys.Supplier.RISCV64 (routineBound_of_valid linked)
open Crypto.Secp256k1.ECDH.RISCV64 (imagesAt)
open Crypto.RISCV64.Linked (Loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def ecdhBase (layout : LinkLayout) (s : CPU) := s.pc + BitVec.ofInt 64 (ecdhOffset layout)
def ecdhImage (layout : LinkLayout) (s : CPU) : Region := ⟨ecdhBase layout s, 0x28e8⟩

def ECDHCode (base : Address) (m : Arm64.Memory) : Prop :=
  Loaded (imagesAt base) m

structure ECDHImage (layout : LinkLayout) (s : CPU) : Prop where
  valid : (ecdhImage layout s).Valid
  apart : (stack s).Disjoint (ecdhImage layout s)
  away : ¬ (ecdhImage layout s).Contains (s.pc + 0x4c#64)
  alignment : (ecdhBase layout s).toNat % 8 = 0
  loaded : ECDHCode (ecdhBase layout s) s.mem
  table : FieldConstants s.mem (ecdhBase layout s + 0x2758#64)

variable {s u : CPU} {layout : LinkLayout}

theorem AtECDH.region (e : AtECDH layout s u) : linked u = ecdhImage layout s := by
  rw [linked, e.pc]
  rfl

theorem AtECDH.cells (e : AtECDH layout s u) (image : ECDHImage layout s)
    (p : Address) (hit : (linked u).Contains p) : u.mem.cells p = s.mem.cells p := by
  rw [e.region] at hit
  exact e.outside p fun stackHit => image.apart _ ⟨stackHit, hit⟩

theorem AtECDH.constants (e : AtECDH layout s u) (image : ECDHImage layout s) :
    FieldConstants u.mem (u.pc + 0x2758#64) := by
  have valid : (linked u).Valid := e.region.symm ▸ image.valid
  have table : FieldConstants s.mem (u.pc + 0x2758#64) := by rw [e.pc]; exact image.table
  have fits : 0x2758 + 400 ≤ (linked u).bytes := by change 0x2758 + 400 ≤ 0x28e8; decide
  exact table.keep (regionSlice_valid _ _ _ valid fits)
    fun p inside => e.cells image p (regionSlice_inside _ _ _ valid fits p inside)

theorem AtECDH.loaded (e : AtECDH layout s u) (image : ECDHImage layout s) :
    ECDHCode u.pc u.mem := by
  have valid : (linked u).Valid := e.region.symm ▸ image.valid
  have same := e.cells image
  have before : ECDHCode u.pc s.mem := by rw [e.pc]; exact image.loaded
  constructor
  · intro i j hj
    have placed := routineBound_of_valid (s := u) valid i
    have hit := placed.2 _ (caller_region_contains_offset _ placed.1 j
      (show j < Crypto.Keccak256.byteLength ((imagesAt u.pc).bytes i) + 2 by omega))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same _ hit))).trans (before.bytes i j hj)
  · intro i j hj
    have placed := routineBound_of_valid (s := u) valid i
    have hit := placed.2 _ (caller_region_contains_offset _ placed.1 j
      (show j < Crypto.Keccak256.byteLength ((imagesAt u.pc).bytes i) + 2 by omega))
    dsimp only
    unfold Arm64.Memory.perm
    rw [same ((imagesAt u.pc).address i + BitVec.ofNat 64 j) hit]
    exact before.readOnly i j hj

end Discv5.DeriveKeys.RISCV64
