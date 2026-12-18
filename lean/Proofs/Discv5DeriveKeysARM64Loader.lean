import Proofs.Discv5DeriveKeysARM64Return
import Proofs.Discv5DeriveKeysConstants

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell codeLoaded_iff)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Discv5.Imported.Secp256k1ECDH.ARM64 (routineBound_of_valid linked images actual)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def ecdhBase (layout : LinkLayout) (s : State) := s.pc + BitVec.ofInt 64 (ecdhOffset layout)
def ecdhImage (layout : LinkLayout) (s : State) : Region := ⟨ecdhBase layout s, 0x1ac8⟩

def ECDHCode (base : Address) (m : Arm64.Memory) : Prop :=
  ∀ i, (images base i).CodeLoaded m

structure ECDHImage (layout : LinkLayout) (s : State) : Prop where
  valid : (ecdhImage layout s).Valid
  apart : (stack s).Disjoint (ecdhImage layout s)
  away : ¬ (ecdhImage layout s).Contains (s.pc + 0x5c#64)
  alignment : (ecdhBase layout s).toNat % 8 = 0
  loaded : ECDHCode (ecdhBase layout s) s.mem
  table : FieldConstants s.mem (ecdhBase layout s + 0x1938#64)

variable {s u : State} {layout : LinkLayout}

theorem AtECDH.region (e : AtECDH layout s u) : linked u = ecdhImage layout s := by
  rw [linked, e.pc]
  rfl

theorem AtECDH.cells (e : AtECDH layout s u) (image : ECDHImage layout s)
    (p : Address) (hit : (linked u).Contains p) : u.mem.cells p = s.mem.cells p := by
  rw [e.region] at hit
  exact e.outside p fun stackHit => image.apart _ ⟨stackHit, hit⟩

theorem AtECDH.constants (e : AtECDH layout s u) (image : ECDHImage layout s) :
    FieldConstants u.mem (u.pc + 0x1938#64) := by
  have valid : (linked u).Valid := e.region.symm ▸ image.valid
  have table : FieldConstants s.mem (u.pc + 0x1938#64) := by rw [e.pc]; exact image.table
  have fits : 0x1938 + 400 ≤ (linked u).bytes := by change 0x1938 + 400 ≤ 0x1ac8; decide
  exact table.keep (regionSlice_valid _ _ _ valid fits)
    fun p inside => e.cells image p (regionSlice_inside _ _ _ valid fits p inside)

theorem AtECDH.loaded (e : AtECDH layout s u) (image : ECDHImage layout s) :
    ECDHCode u.pc u.mem := by
  have valid : (linked u).Valid := e.region.symm ▸ image.valid
  have same := e.cells image
  have before : ECDHCode u.pc s.mem := by rw [e.pc]; exact image.loaded
  intro i
  have placed := routineBound_of_valid (s := u) valid i
  rw [← actual] at placed
  obtain ⟨aligned, fit, bytes⟩ := codeLoaded_iff.mp (before i)
  refine codeLoaded_iff.mpr ⟨aligned, fit, ?_⟩
  intro j hj
  have hit := placed.2 _ (caller_region_contains_offset _ placed.1 j hj)
  have eq := same _ hit
  obtain ⟨byte, perm, notLazy⟩ := bytes j hj
  refine ⟨(read8_of_cell _ eq).trans byte, ?_, ?_⟩
  · unfold Arm64.Memory.perm
    rw [eq]
    exact perm
  · unfold Arm64.Memory.isLazyFree
    rw [eq]
    exact notLazy

end Discv5.DeriveKeys.ARM64
