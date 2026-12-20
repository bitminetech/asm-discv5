import ImportedProofs.Secp256k1Sign.GeometryARM64

namespace Discv5.IDSign.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Authority Region)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign (SourceTable work)
open Crypto.Secp256k1.Sign.ARM64 (Loader SourceReads ScalarContext MacImages frame localBase
  orderPool primePool macSystem destination SameImage)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.ECDH.ARM64 (Reads)

set_option maxRecDepth 25000
set_option maxHeartbeats 3800000

def literals (base : Address) : Region := ⟨primePool base, 464⟩
def nestedBase (s : State) := s.sp - 288#64 - 1104#64

/-- The copy, hash and spill stages may change scratch bytes. The
    arithmetic and HMAC image grants use only the stable portion of RAM
    and the permissions on the signer's working area. -/
structure ImageMemory (s t : State) : Prop where
  outside : ∀ p, ¬ (stack s).Contains p → t.mem.cells p = s.mem.cells p
  permissions : ∀ p, (work (nestedBase s) 928).Contains p → t.mem.perm p = s.mem.perm p

def signerCode (base p : Address) : Prop :=
  let program := Crypto.Secp256k1.Sign.ARM64.program .linux base ()
  (⟨program.base,program.code.length⟩ : Region).Contains p

structure SignImages (s : State) (base : Address) (a : Authority) : Prop where
  code : (Crypto.Secp256k1.Sign.ARM64.program .linux base ()).CodeLoaded s.mem
  away : ∀ p, (stack s).Contains p → ¬ signerCode base p
  table : Crypto.AES128GCMAE.ARM64.Readable s.mem (literals base)
  separate : (stack s).Disjoint (literals base)
  output : (Discv5.IDSign.ARM64.output s).Disjoint (literals base)
  order : readLimbs s.mem (primePool base + 104#64) = Crypto.Secp256k1.PublicKey.orderWords
  constants : SourceTable s.mem (primePool base)
  scalar : ∀ t, ImageMemory s t →
    ScalarContext .linux base (nestedBase s) (primePool base + 104#64) t
  mac : ∀ t, ImageMemory s t → MacImages false (macSystem .linux)
    (base + destination .linux .mac) (nestedBase s) t a

namespace Site
variable {layout : LinkLayout} {s child : State} {a : Authority} {base : Address}
variable (h : Site layout s child)
include h

theorem local_address : localBase child = nestedBase s := by
  rw [localBase, h.sp]; rfl

theorem saved_outside (p : Address) (off : ¬ (stack s).Contains p) :
    96 ≤ (p - (child.sp - 96#64)).toNat := by
  have low := h.entry.stackSize
  rw [h.sp]
  simp only [stack, Crypto.HMACSHA256.stackRegion, Region.Contains] at off
  bv_omega

theorem stable {t : State} (same : SameImage child t) : ImageMemory s t := by
  constructor
  · intro p hp
    exact (same p (h.saved_outside p hp)).trans (h.outside p hp)
  · intro p hp
    have low := h.entry.stackSize
    have away : 96 ≤ (p - (child.sp - 96#64)).toNat := by
      rw [h.sp]
      simp only [work, nestedBase, Region.Contains] at hp
      bv_omega
    rw [← h.permissions p]
    simp only [Memory.perm, same p away]

theorem constant (assets : SignImages s base a) (k : Nat) (fit : k + 32 ≤ 464) :
    readLimbs child.mem (primePool base + BitVec.ofNat 64 k) =
    readLimbs s.mem (primePool base + BitVec.ofNat 64 k) :=
  read_limbs_on assets.table.valid (fun p hp => h.outside p (fun hit => assets.separate p ⟨hit,hp⟩))
    k fit

theorem constant_grant (assets : SignImages s base a) (k : Nat) (fit : k + 32 ≤ 464) :
    Reads child.mem (primePool base + BitVec.ofNat 64 k) := by
  intro i
  apply h.readable
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read _ _ assets.table.valid assets.table.bytes _ _
    (by change k + 8 * i.val + 8 ≤ 464; omega)

theorem clear_table (assets : SignImages s base a) (i : Nat) (hi : i < 272) :
    ¬ (frame child).Contains (primePool base + BitVec.ofNat 64 i) :=
  fun hit => assets.separate _ ⟨h.frame_inside _ hit,
    caller_region_contains_offset _ assets.table.valid i (by change i < 464; omega)⟩

theorem loader (assets : SignImages s base a) : Loader false .linux base a child := by
  refine ⟨?_, ?_, ?_, ?_, h.clear_table assets, ?_⟩
  · rw [h.local_address]
    exact fun t same => assets.scalar t (h.stable same)
  · rw [h.local_address]
    exact fun t same => assets.mac t (h.stable same)
  · have eq := h.constant assets
    exact ⟨(congrArg Crypto.P256.ModAdd.Words.value (eq 176 (by decide))).trans assets.constants.square,
      (congrArg Crypto.P256.ModAdd.Words.value (eq 208 (by decide))).trans assets.constants.x,
      (congrArg Crypto.P256.ModAdd.Words.value (eq 240 (by decide))).trans assets.constants.y,
      (congrArg Crypto.P256.ModAdd.Words.value (eq 40 (by decide))).trans assets.constants.z⟩
  · exact ⟨h.constant_grant assets 176 (by decide), h.constant_grant assets 208 (by decide),
      h.constant_grant assets 240 (by decide), h.constant_grant assets 40 (by decide)⟩
  · intro i hi
    have valid := regionSlice_valid _ 928 1104 h.entry.stackGrant.valid
      (by change 928 + 1104 ≤ 2320; decide)
    rw [← h.frame_window] at valid
    have bound := caller_outside_delta _ valid _ (h.clear_table assets i hi)
    exact Nat.le_trans (by decide : 1000 ≤ 1104) bound

end Site
end Discv5.IDSign.ARM64
