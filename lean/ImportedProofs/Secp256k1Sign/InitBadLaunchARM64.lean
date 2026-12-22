import ImportedProofs.Secp256k1Sign.InitBadRegionsARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

theorem saved : SaveAccess cpu := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  change ∀ i : Fin 12, ram.canWrite (919664 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  decide +kernel

theorem launch : Launch plan cpu config := by
  refine ⟨placed,rfl,saved,?_,?_,isolation.config.stage⟩
  · intro j hj
    change contents (BitVec.ofNat 64 131072 + BitVec.ofNat 64 j).toNat = _
    rw [location (by omega),contents,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),Nat.add_sub_cancel_left]
  · intro j hj
    apply outside_save
    left
    change (BitVec.ofNat 64 131072 + BitVec.ofNat 64 j).toNat < 919664
    rw [location (by omega)]
    omega

theorem pool : Pool cpu.mem.read8 args.pool := by
  intro j hj
  have len : labels.length ≤ 256 := by decide +kernel
  change contents (BitVec.ofNat 64 2093408 + BitVec.ofNat 64 j).toNat = _
  rw [location (by omega),contents,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega),Nat.add_sub_cancel_left,getElem!_pos labels j hj]

theorem off_table (j : Nat) (hj : j < labels.length) :
    Outside cpu (args.pool + BitVec.ofNat 64 j) := by
  have len : labels.length ≤ 256 := by decide +kernel
  apply outside_save
  right
  change 919760 ≤ (BitVec.ofNat 64 2093408 + BitVec.ofNat 64 j).toNat
  rw [location (by omega)]
  omega

theorem extent_eq : (bytes .linuxNode).length = 360 := by decide +kernel

theorem rx {q : Address} (hi : 1048576 ≤ q.toNat) : cpu.mem.perm q = some Perm.rx := by
  change some (if 1048576 ≤ q.toNat then Perm.rx else ⟨true,true,false,false,true⟩).rwx = some Perm.rx
  rw [if_pos hi]
  rfl

theorem image : Installed plan.link args.base cpu := by
  change Installed .linuxNode 2097152 cpu
  refine ⟨by rw [extent_eq]; decide,by decide,?_,?_⟩
  · intro j hj
    rw [extent_eq] at hj
    change contents (BitVec.ofNat 64 2097152 + BitVec.ofNat 64 j).toNat = _
    rw [location (by omega),contents,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  · apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j hj
    rw [extent_eq] at hj
    rw [rx]
    · rfl
    change 1048576 ≤ (BitVec.ofNat 64 2097152 + BitVec.ofNat 64 j).toNat
    rw [location (by omega)]
    omega

theorem open_text : OpenText plan cpu := by
  have size_eq : size plan = 360 := extent_eq
  refine ⟨?_,?_,?_⟩
  · intro j hj
    refine ⟨image.loaded _ hj,?_⟩
    rw [size_eq] at hj
    rw [rx]
    · rfl
    change 1048576 ≤ (BitVec.ofNat 64 2097152 + BitVec.ofNat 64 j).toNat
    rw [location (by omega)]
    omega
  · intro j hj
    rw [size_eq] at hj
    apply outside_save
    right
    change 919760 ≤ (BitVec.ofNat 64 2097152 + BitVec.ofNat 64 j).toNat
    rw [location (by omega)]
    omega
  · rw [size_eq]
    exact outside_key (b := 2097152) (by decide) (by decide)

end Discv5.Init.ARM64.Example
