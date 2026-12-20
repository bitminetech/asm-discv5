import Proofs.Discv5DeriveKeysX86_64Return
import Proofs.Discv5DeriveKeysConstants
import Proofs.Discv5DeriveKeysX86_64SupplierFirst

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.Secp256k1.ECDH.X86_64 renaming family → familyAt
open Crypto.Secp256k1.ECDH.X86_64 (codeRegion)
open Crypto.Secp256k1.ECDH.X86_64.Discv5Peer (routineOffset image_address image_fixed bounds)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def ecdhBase (layout : LinkLayout) (s : Cpu) := s.rip + BitVec.ofInt 64 (ecdhOffset layout)
def ecdhImage (layout : LinkLayout) (s : Cpu) : Region := ⟨ecdhBase layout s, 0x23b8⟩

def linked (u : Cpu) : Region := ⟨u.rip, 0x23b8⟩

theorem routineBound_of_valid {s : Cpu} (valid : (linked s).Valid)
    (i : Crypto.Secp256k1.ECDH.X86_64.Image) :
    (codeRegion s.rip i).Valid ∧ ∀ p, (codeRegion s.rip i).Contains p → (linked s).Contains p := by
  have fits : routineOffset i + Crypto.Keccak256.byteLength ((familyAt 0#64).bytes i) ≤ (linked s).bytes :=
    (bounds i).trans (by change 0x2228 ≤ 0x23b8;decide)
  have slice : codeRegion s.rip i = regionSlice (linked s) (routineOffset i)
      (Crypto.Keccak256.byteLength ((familyAt 0#64).bytes i)) := by
    unfold codeRegion
    rw [image_address,image_fixed]
    rfl
  rw [slice]
  exact ⟨regionSlice_valid _ _ _ valid fits,regionSlice_inside _ _ _ valid fits⟩

def ECDHCode (base : Address) (state : Cpu) : Prop :=
  ∀ i, loaded ((familyAt base).bytes i) ((familyAt base).address i) state

structure ECDHImage (layout : LinkLayout) (s : Cpu) : Prop where
  valid : (ecdhImage layout s).Valid
  apart : (stack s).Disjoint (ecdhImage layout s)
  alignment : (ecdhBase layout s).toNat % 8 = 0
  loaded : ECDHCode (ecdhBase layout s) s
  table : FieldConstants (byteView s.mem) (ecdhBase layout s + 0x2228#64)

variable {s u : Cpu} {layout : LinkLayout}

theorem AtECDH.region (e : AtECDH layout s u) : linked u = ecdhImage layout s := by
  rw [linked, e.pc]
  rfl

theorem AtECDH.cells (e : AtECDH layout s u) (image : ECDHImage layout s)
    (p : Address) (hit : (linked u).Contains p) : (byteView u.mem).cells p = (byteView s.mem).cells p := by
  rw [e.region] at hit
  exact e.outside p fun stackHit => image.apart _ ⟨stackHit, hit⟩

theorem AtECDH.constants (e : AtECDH layout s u) (image : ECDHImage layout s) :
    FieldConstants (byteView u.mem) (u.rip + 0x2228#64) := by
  have valid : (linked u).Valid := e.region.symm ▸ image.valid
  have table : FieldConstants (byteView s.mem) (u.rip + 0x2228#64) := by rw [e.pc]; exact image.table
  have fits : 0x2228 + 400 ≤ (linked u).bytes := by change 0x2228 + 400 ≤ 0x23b8; decide
  exact table.keep (regionSlice_valid _ _ _ valid fits)
    fun p inside => e.cells image p (regionSlice_inside _ _ _ valid fits p inside)

theorem AtECDH.loaded (e : AtECDH layout s u) (image : ECDHImage layout s) :
    ECDHCode u.rip u := by
  have valid : (linked u).Valid := e.region.symm ▸ image.valid
  have same := e.cells image
  have before : ECDHCode u.rip s := by rw [e.pc]; exact image.loaded
  intro i j hj
  have placed := routineBound_of_valid (s := u) valid i
  have hit := placed.2 _ (caller_region_contains_offset _ placed.1 j hj)
  have eq := read8_of_cell _ (same _ hit)
  exact (congrArg UInt8.ofBitVec eq).trans (before i j hj)

end Discv5.DeriveKeys.X86_64
