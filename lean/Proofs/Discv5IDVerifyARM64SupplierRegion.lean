import Proofs.Discv5IDVerifyARM64SupplierFetch

namespace Discv5.IDVerify.Supplier.ARM64

open Crypto.Baseline (Region)
open Crypto.Secp256k1
open Crypto.Secp256k1.Verify.ARM64

set_option maxRecDepth 30000
set_option maxHeartbeats 5400000

abbrev Addr := BitVec 64

/-- Text followed by the pinned supplier's entire 464-byte constant table. -/
def region (base : Addr) : Region := ⟨base,0x1420⟩

variable {b p : Addr}

theorem table_inside (ok : (region b).Valid)
    (h : (⟨primePool b,464⟩ : Region).Contains p) : (region b).Contains p := by
  simp only [region,Region.Valid,Region.Contains,primePool] at *
  bv_omega

def covers (b : Addr) (pr : Arm64.Program) (start : Nat := 800) :=
  ∀ p, (⟨pr.base,pr.code.length⟩ : Region).Contains p →
    (region b).Contains p ∧ b.toNat + start ≤ p.toNat

private theorem covered (ok : (region b).Valid) {pr : Arm64.Program} (off size : Nat)
    (start : Nat) (fit : start ≤ off ∧ off+size ≤ 4688) (loc : pr.base = b + BitVec.ofNat 64 off)
    (extent : pr.code.length = size) : covers b pr start := by
  intro p h
  rw [loc,extent] at h
  simp only [region,Region.Valid,Region.Contains] at *
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem lift_covers (ok : (region b).Valid) (j : LiftX.ARM64.Image) :
    covers b (LiftX.ARM64.imageAt (liftBase b) j) := by
  cases j with
  | wrapper => exact covered ok 800 476 800 (by decide) rfl rfl
  | power =>
    refine covered ok 3344 244 800 (by decide) ?_ rfl
    change b + 800#64 + 2544#64 = _
    rw [BitVec.add_assoc]; rfl
  | field op =>
    cases op with
    | mul =>
      refine covered ok 3600 896 800 (by decide) ?_ rfl
      change b + 800#64 + 2544#64 + 256#64 = _
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    | add =>
      refine covered ok 4496 96 800 (by decide) ?_ rfl
      change b + 800#64 + 3696#64 = _
      rw [BitVec.add_assoc]; rfl
    | sub =>
      refine covered ok 4592 92 800 (by decide) ?_ rfl
      change b + 800#64 + 3792#64 = _
      rw [BitVec.add_assoc]; rfl

private theorem section1 (ok : (region b).Valid) (j : Unit) :
    covers b (program b j) 0 := by
  refine covered ok 0 800 0 (by decide) ?_ rfl
  exact (BitVec.add_zero b).symm

theorem product_covers (ok : (region b).Valid) (j : PointMul.ARM64.Image) :
    covers b (PointMul.ARM64.imageAt (b + destination .multiply) j) := by
  cases j with
  | main => exact covered ok 1280 364 800 (by decide) rfl rfl
  | add r =>
    cases r with
    | parent =>
      refine covered ok 1648 952 800 (by decide) ?_ rfl
      change b + 1280#64 + 368#64 = _
      rw [BitVec.add_assoc]; rfl
    | field op =>
      cases op with
      | mul =>
        refine covered ok 3600 896 800 (by decide) ?_ rfl
        change b + 1280#64 + 368#64 + 1952#64 - _ + _ = _
        rw [BitVec.sub_add_cancel,BitVec.add_assoc,BitVec.add_assoc]; rfl
      | add =>
        refine covered ok 4496 96 800 (by decide) ?_ rfl
        change b + 1280#64 + 368#64 + 2848#64 - _ + _ = _
        rw [BitVec.sub_add_cancel,BitVec.add_assoc,BitVec.add_assoc]; rfl
      | sub =>
        refine covered ok 4592 92 800 (by decide) ?_ rfl
        change b + 1280#64 + 368#64 + 2944#64 - _ + _ = _
        rw [BitVec.sub_add_cancel,BitVec.add_assoc,BitVec.add_assoc]; rfl
  | double r =>
    cases r with
    | parent =>
      refine covered ok 2608 580 800 (by decide) ?_ rfl
      change b + 1280#64 + 1328#64 = _
      rw [BitVec.add_assoc]; rfl
    | field op =>
      cases op with
      | mul =>
        refine covered ok 3600 896 800 (by decide) ?_ rfl
        change b + 1280#64 + 1328#64 + 992#64 - _ + _ = _
        rw [BitVec.sub_add_cancel,BitVec.add_assoc,BitVec.add_assoc]; rfl
      | add =>
        refine covered ok 4496 96 800 (by decide) ?_ rfl
        change b + 1280#64 + 1328#64 + 1888#64 - _ + _ = _
        rw [BitVec.sub_add_cancel,BitVec.add_assoc,BitVec.add_assoc]; rfl
      | sub =>
        refine covered ok 4592 92 800 (by decide) ?_ rfl
        change b + 1280#64 + 1328#64 + 1984#64 - _ + _ = _
        rw [BitVec.sub_add_cancel,BitVec.add_assoc,BitVec.add_assoc]; rfl

theorem affine_covers (ok : (region b).Valid) (j : PointAffine.ARM64.Image) :
    covers b (PointAffine.ARM64.imageAt (b + destination .affine) j) := by
  cases j with
  | wrapper => exact covered ok 3200 144 800 (by decide) rfl rfl
  | leaf r =>
    cases r with
    | exponentiate =>
      refine covered ok 3344 244 800 (by decide) ?_ rfl
      change b + 3200#64 + 144#64 = _
      rw [BitVec.add_assoc]; rfl
    | multiply =>
      refine covered ok 3600 896 800 (by decide) ?_ rfl
      change b + 3200#64 + 144#64 + 256#64 = _
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl

private theorem section4 (ok : (region b).Valid) (j : Fin 8) :
    covers b (leafImage b j) := by
  have cases8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine covered ok 3600 896 800 (by decide) ?_ rfl
    change b + 3600#64 - _ + _ = _
    rw [BitVec.sub_add_cancel]
  · refine covered ok 3344 896 800 (by decide) ?_ rfl
    change b + 3344#64 - _ + _ = _
    rw [BitVec.sub_add_cancel]
  · refine covered ok 3600 896 800 (by decide) ?_ rfl
    change b + 3600#64 - _ + _ = _
    rw [BitVec.sub_add_cancel]
  · refine covered ok 3600 896 800 (by decide) ?_ rfl
    change b + 3600#64 - _ + _ = _
    rw [BitVec.sub_add_cancel]
  · refine covered ok 3600 896 800 (by decide) ?_ rfl
    change b + 3600#64 - _ + _ = _
    rw [BitVec.sub_add_cancel]
  · refine covered ok 3600 896 800 (by decide) ?_ rfl
    change b + 3600#64 - _ + _ = _
    rw [BitVec.sub_add_cancel]
  · refine covered ok 3600 896 800 (by decide) ?_ rfl
    change b + 3600#64 - _ + _ = _
    rw [BitVec.sub_add_cancel]
  · refine covered ok 3600 896 800 (by decide) ?_ rfl
    change b + 3600#64 - _ + _ = _
    rw [BitVec.sub_add_cancel]

theorem text_inside (ok : (region b).Valid) (h : linkedText b p) : (region b).Contains p := by
  rcases h with ⟨j,h⟩|⟨j,h⟩|⟨j,h⟩|⟨j,h⟩|⟨j,h⟩
  · exact (lift_covers ok j p h).1
  · exact (section1 ok j p h).1
  · exact (product_covers ok j p h).1
  · exact (affine_covers ok j p h).1
  · exact (section4 ok j p h).1

end Discv5.IDVerify.Supplier.ARM64
