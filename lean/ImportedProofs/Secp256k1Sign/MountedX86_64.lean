import ImportedProofs.Secp256k1Sign.GeometryX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.X86_64 (byteView)
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.PointLoad.X86_64 (Readable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign (SourceTable)
open Crypto.Secp256k1.Sign.X86_64 (Loader SourceReads ScalarContext MacImages frame localBase
  orderPool primePool macSystem destination SameImage Allowed linkedText)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000

def literals (base : Val) : Region := ⟨primePool base,464⟩
def nestedBase (s : Cpu) := s.regs.get .rsp - 256#64 - 1064#64
def residentByte (base p : Val) :=
  linkedText false .linux base p ∨ (literals base).Contains p

def ImageMemory (base : Val) (s t : Cpu) :=
  ∀ p, residentByte base p → (byteView t.mem).cells p = (byteView s.mem).cells p

/-- Read-only images and permissions of the linked signer. Scratch and
    unrelated bytes, including every private spill slot, are unrestricted. -/
structure SignImages (s : Cpu) (base : Val) (a : Authority) : Prop where
  separate : ∀ p, (stack s).Contains p → ¬residentByte base p
  output : (Discv5.IDSign.X86_64.output s).Disjoint (literals base)
  table : Readable a (literals base)
  order : readLimbs (byteView s.mem) (primePool base + 104#64) = Crypto.Secp256k1.PublicKey.orderWords
  constants : SourceTable (byteView s.mem) (primePool base)
  scalar : ∀ t, ImageMemory base s t →
    ScalarContext .linux base a (nestedBase s) (primePool base + 104#64) t
  mac : ∀ t, ImageMemory base s t → MacImages false (macSystem .linux)
    (base + destination .linux .mac) (nestedBase s) t a
  hmac : canonical (base + destination .linux .mac) = true
  link : ∀ j, canonical (base + BitVec.ofNat 64
    (Crypto.Secp256k1.Sign.X86_64.site (Crypto.Secp256k1.Sign.X86_64.macSite j)) + 5#64) = true
  target : canonical (base + 0x784#64) = true
  exitTarget : canonical (base + 0x7b6#64) = true
  retry : canonical (base + 0x3ab#64) = true
  reject : canonical (base + 0x8bb#64) = true

namespace Site
variable {layout : LinkLayout} {s child : Cpu} {a : Authority} {base : Val}
variable (h : Site layout s child)
include h

theorem local_address : localBase child = nestedBase s := by rw [localBase,h.sp]; rfl

theorem saved_outside (p : Val) (off : ¬ (stack s).Contains p) :
    48 ≤ (p - (child.regs.get .rsp - 48#64)).toNat := by
  have low := h.entry.stackSize
  rw [h.sp]
  simp only [stack, Crypto.HMACSHA256.stackRegion, Region.Contains] at off
  bv_omega

theorem stable {t : Cpu} (assets : SignImages s base a)
    (mem : ImageMemory base s child) (same : SameImage child t) : ImageMemory base s t := by
  intro p hp
  exact (same p (h.saved_outside p (fun hit => assets.separate p hit hp))).trans (mem p hp)

omit h in
theorem constant (assets : SignImages s base a) (mem : ImageMemory base s child)
    (k : Nat) (fit : k + 32 ≤ 464) :
    readLimbs (byteView child.mem) (primePool base + BitVec.ofNat 64 k) =
    readLimbs (byteView s.mem) (primePool base + BitVec.ofNat 64 k) :=
  read_limbs_on assets.table.valid (fun p hp => mem p (.inr hp)) k fit

omit h in
theorem constant_grant (assets : SignImages s base a) (k : Nat) (fit : k + 32 ≤ 464) :
    Allowed a false (primePool base + BitVec.ofNat 64 k) := by
  intro i p hit
  obtain ⟨j,hj,rfl⟩ := hit
  change j < 8 at hj
  apply assets.table.grant
  change (literals base).Contains (primePool base + BitVec.ofNat 64 k + BitVec.ofNat 64 (8 * i.val) +
    BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ assets.table.valid _ (by
    change k + (8 * i.val + j) < 464
    omega)

theorem clear_table (assets : SignImages s base a) (i : Nat) (hi : i < 272) :
    ¬ (frame child).Contains (primePool base + BitVec.ofNat 64 i) :=
  fun hit => assets.separate _ (h.frame_inside _ hit) (.inr
    (caller_region_contains_offset _ assets.table.valid i (by change i < 464; omega)))

theorem loader (assets : SignImages s base a) (mem : ImageMemory base s child)
    (forward : child.flags.df = false) : Loader false .linux base a child := by
  refine ⟨?_, ?_, ?_, ?_, h.clear_table assets, ?_, forward, assets.hmac, assets.link, assets.target,
    assets.exitTarget, assets.retry⟩
  · rw [h.local_address]
    exact fun t same => assets.scalar t (h.stable assets mem same)
  · rw [h.local_address]
    exact fun t same => assets.mac t (h.stable assets mem same)
  · have eq := constant assets mem
    exact ⟨(congrArg Crypto.P256.ModAdd.Words.value (eq 176 (by decide))).trans assets.constants.square,
      (congrArg Crypto.P256.ModAdd.Words.value (eq 208 (by decide))).trans assets.constants.x,
      (congrArg Crypto.P256.ModAdd.Words.value (eq 240 (by decide))).trans assets.constants.y,
      (congrArg Crypto.P256.ModAdd.Words.value (eq 40 (by decide))).trans assets.constants.z⟩
  · exact ⟨constant_grant assets 176 (by decide), constant_grant assets 208 (by decide),
      constant_grant assets 240 (by decide), constant_grant assets 40 (by decide)⟩
  · intro i hi
    have valid := regionSlice_valid _ 920 1064 h.entry.valid
      (by change 920 + 1064 ≤ 2240; decide)
    rw [← h.frame_window] at valid
    have bound := caller_outside_delta _ valid _ (h.clear_table assets i hi)
    exact Nat.le_trans (by decide : 1000 ≤ 1064) bound

end Site
end Discv5.IDSign.X86_64
