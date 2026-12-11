import ImportedProofs.Discv5RandomRISCV64.SHARegion

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Discv5.Hash.RISCV64 (LinkedImage)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Discv5.Reseed.RISCV64 (KeepsEager)

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

attribute [local irreducible] staged

def stateRegion (s : CPU) : Region := ⟨s.reg 9 + 112#64,40⟩
def localFrame (s : CPU) : Region := ⟨s.reg 2,208⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 18,remaining s⟩
def wrapperRegion (linked : LinkedImage) : Region := ⟨wrappedAddress linked,156⟩

theorem stack_region_inside (s : CPU) (bottom : 480 ≤ (s.reg 2).toNat)
    (p : Addr) (inside : (localFrame s).Contains p) : (wholeFrame s).Contains p := by
  have below : (s.reg 2 - 480#64).toNat = (s.reg 2).toNat - 480 := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · exact bottom
  change (s.reg 2).toNat ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat + 208 at inside
  change (s.reg 2 - 480#64).toNat ≤ p.toNat ∧ p.toNat < (s.reg 2 - 480#64).toNat + 688
  rw [below]
  omega

theorem state_offset {s : CPU} (valid : (stateRegion s).Valid) (i : Nat) (inside : i < 40) :
    (stateRegion s).Contains (s.reg 9 + BitVec.ofNat 64 (112 + i)) := by
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  exact caller_region_contains_offset (stateRegion s) valid i inside

theorem scratch_apart {s : CPU} (stackValid : (localFrame s).Valid) (stateValid : (stateRegion s).Valid)
    (separate : (localFrame s).Disjoint (stateRegion s)) : scratchApart s := by
  intro i onStack j inState h
  have a := caller_region_contains_offset (localFrame s) stackValid i onStack
  change (localFrame s).Contains (s.reg 2 + BitVec.ofNat 64 i) at a
  rw [h] at a
  exact separate _ ⟨a,state_offset stateValid j inState⟩

theorem stage_preserves_region (linked : LinkedImage) (s : CPU) (apart : scratchApart s)
    (stackValid : (localFrame s).Valid) (stateValid : (stateRegion s).Valid)
    (region : Region) (stackApart : (localFrame s).Disjoint region)
    (stateApart : (stateRegion s).Disjoint region) (p : Addr) (inside : region.Contains p) :
    (staged linked s).mem.read8 p = s.mem.read8 p := by
  refine staged_keeps_byte linked s apart p ?_ ?_
  · intro o member i h
    have bounds : ∀ o ∈ payloadSlots, o + 8 ≤ 208 := by decide +kernel
    have q := caller_region_contains_offset (localFrame s) stackValid (o + i.val)
      (by change o + i.val < 208; have := bounds o member; have := i.isLt; omega)
    exact stackApart p ⟨h.symm ▸ q,inside⟩
  · intro i h
    have q := state_offset stateValid (32 + i.val) (by have := i.isLt; omega)
    rw [← Nat.add_assoc] at q
    exact stateApart p ⟨h.symm ▸ q,inside⟩

theorem sha_geometry_from_regions (linked : LinkedImage) (s : CPU)
    (sha : SHARegionGrant linked s) (stateValid : (stateRegion s).Valid)
    (frameState : (localFrame s).Disjoint (stateRegion s))
    (stateCode : (stateRegion s).Disjoint (callerImage (shaAddress linked))) :
    SHAAdmission (shaAddress linked) (shaEntered linked s) := by
  have valid : (localFrame s).Valid := sha.top
  apply sha_geometry linked s sha
  intro i within
  let a := shaAddress linked + BitVec.ofNat 64 i
  have loaded := sha.imageLoaded i within
  have there : (callerImage (shaAddress linked)).Contains a :=
    caller_region_contains_offset (callerImage (shaAddress linked)) sha.imageFit i within
  have stack : (localFrame s).Disjoint (callerImage (shaAddress linked)) :=
     fun p h => sha.separate p ⟨stack_region_inside s sha.bottom p h.1,h.2⟩
  exact (stage_preserves_region linked s (scratch_apart valid stateValid frameState)
    valid stateValid _ stack stateCode a there).trans loaded

end Discv5.Random.RISCV64
