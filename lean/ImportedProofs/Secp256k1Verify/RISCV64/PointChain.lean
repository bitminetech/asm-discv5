import ImportedProofs.Secp256k1Verify.RISCV64.ScalarChain
import ImportedProofs.Secp256k1Verify.RISCV64.AddLocal
import ImportedProofs.Secp256k1Verify.RISCV64.AffineLocal
import ImportedProofs.Secp256k1Verify.Point

namespace Discv5.Imported.Secp256k1Verify.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_subset)
open Secp256k1PointAdd (affine)
open Secp256k1PointDouble (Point FieldElement montgomeryPoint)
open Secp256k1PointMul.RISCV64 (pointAt ValueAt Reduced)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def pointCost : Nat := 2 * (4 + Secp256k1PointMul.RISCV64.instructionCount) +
  (4 + Secp256k1PointAdd.RISCV64.stepBound) +
  (3 + Secp256k1PointAffine.RISCV64.stepBound)

structure ComputedPoint (s u t : CPU) (key : Point FieldElement) (g q r : Nat) : Prop where
  pc : t.pc = s.pc + 0x652#64
  state : ScalarState s t
  signatureR : localWord s t 544 = r
  check : 0 < r →
    decide (localWord s t 480 % order = r) = checkPoint r (verificationPoint (affine key) g q)
  frame : ∀ p, ¬ (pointWork s).Contains p → ¬ (pointSlot s 192 352).Contains p → t.mem.cells p = u.mem.cells p

theorem Entry.local_value {s u t : CPU} (h : Entry s) (off : Nat)
    (fit : off+32 ≤ 944) (stable : ∀ p, (pointSlot s off 32).Contains p → t.mem.cells p = u.mem.cells p) :
    localWord s t off = localWord s u off := by
  have bound : 992+off+32 ≤ (stack s).bytes := by change _ ≤ 1936; omega
  exact congrArg Crypto.P256.ModAdd.Words.value
    (read_limbs_of_agreement u.mem t.mem _ (regionSlice_valid _ _ _ h.stackRead.extent bound)
      (by change 32 ≤ 32; decide) stable)

private theorem point_slot_shift (s : CPU) (off j n : Nat) :
    (pointSlot s off n).base + BitVec.ofNat 64 j = (pointSlot s (off+j) 32).base := by
  rw [point_slot_base, point_slot_base, BitVec.ofNat_add, BitVec.add_assoc]

theorem Entry.point_unchanged {s u t : CPU} (h : Entry s) (off : Nat)
    (fit : off + 96 ≤ 944) (same : ∀ p, (pointSlot s off 96).Contains p → t.mem.cells p = u.mem.cells p) :
    pointAt t.mem (pointSlot s off 96).base = pointAt u.mem (pointSlot s off 96).base ∧
      (Reduced t.mem (pointSlot s off 96).base ↔ Reduced u.mem (pointSlot s off 96).base) := by
  have keep (j : Nat) (bound : j+32 ≤ 96) :
      ValueAt t.mem ((pointSlot s off 96).base + BitVec.ofNat 64 j) =
        ValueAt u.mem ((pointSlot s off 96).base + BitVec.ofNat 64 j) := by
    rw [point_slot_shift]
    exact h.local_value (off+j) (by omega) (fun p hit => same p
      (regionSlice_subset _ _ _ (992+off) 96 h.stackRead.extent (by omega) (by omega)
        (by change _ ≤ 1936; omega) p hit))
  have first := keep 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at first
  have second := keep 32 (by decide)
  have third := keep 64 (by decide)
  constructor
  · change montgomeryPoint (ValueAt t.mem (pointSlot s off 96).base)
      (ValueAt t.mem ((pointSlot s off 96).base + 32#64)) (ValueAt t.mem ((pointSlot s off 96).base + 64#64)) =
      montgomeryPoint (ValueAt u.mem (pointSlot s off 96).base)
        (ValueAt u.mem ((pointSlot s off 96).base + 32#64)) (ValueAt u.mem ((pointSlot s off 96).base + 64#64))
    rw [first,second,third]
  · constructor <;> intro x <;> constructor
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq first.symm) x.x
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq second.symm) x.y
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq third.symm) x.z
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq first) x.x
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq second) x.y
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq third) x.z

attribute [local irreducible] Site.calledState

def PointsTrace (s u : CPU) (events : List (List Access)) : Prop :=
  ∃ v w x e₁ e₂ e₃ e₄, PointMulTrace s u .generatorProduct e₁ ∧ PointMulTrace s v .keyProduct e₂ ∧
    PointAddTrace s w e₃ ∧ AffineTrace s x e₄ ∧ events = ((e₁ ++ e₂) ++ e₃) ++ e₄

theorem CallableEntry.compute_point_observed {s u : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.generatorProduct.argumentOffset)
    (state : ScalarState s u) (curve : CurveConstants s)
    (gen : LocalPoint s u 96) (pub : LocalPoint s u 0) (key : Point FieldElement)
    (generatorValue : pointAt u.mem (pointSlot s 96 96).base = generatorProjective)
    (keyValue : pointAt u.mem (pointSlot s 0 96).base = key)
    {g q r : Nat} (first : localWord s u 672 = g) (second : localWord s u 704 = q)
    (rAt : localWord s u 544 = r) :
    ∃ t events, Replay (images s.pc) u events t ∧ ComputedPoint s u t key g q r ∧
      events.length ≤ pointCost ∧ PointsTrace s u events := by
  let h := c.geometry
  obtain ⟨v, e₁, run₁, genProduct, n₁, traced₁⟩ := c.point_mul_local curve .generatorProduct (by decide)
    past pc state gen
  have apart (p : Addr) (hit : (pointSlot s 0 96).Contains p) : ¬ (pointWork s).Contains p :=
    fun inside => regionSlices_disjoint _ 0 992 992 96 h.stackRead.extent (by decide)
      (by change _ ≤ 1936; decide) p ⟨inside,hit⟩
  have keepKey := h.point_unchanged 0 (by decide) (fun p hit => genProduct.frame p (apart p hit)
    (fun inside => regionSlices_disjoint _ 992 96 1184 96 h.stackRead.extent (by decide)
      (by change _ ≤ 1936; decide) p ⟨hit,inside⟩))
  have vKey : LocalPoint s v 0 := ⟨keepKey.2.mpr pub.reduced, keepKey.1.symm ▸ pub.valid⟩
  have vQ : localWord s v 704 = q := (h.local_value 704 (by decide) (fun p hit =>
    genProduct.frame p (fun inside => regionSlices_disjoint _ 0 992 1696 32 h.stackRead.extent
      (by decide) (by change _ ≤ 1936; decide) p ⟨inside,hit⟩)
      (fun inside => regionSlices_disjoint _ 1184 96 1696 32 h.stackRead.extent
        (by decide) (by change _ ≤ 1936; decide) p ⟨inside,hit⟩))).trans second
  obtain ⟨w, e₂, run₂, keyProduct, n₂, traced₂⟩ := c.point_mul_local curve .keyProduct (by decide)
    (past.append run₁) genProduct.pc genProduct.state vKey
  have keepGen := h.point_unchanged 192 (by decide) (fun p hit => keyProduct.frame p
    (fun inside => regionSlices_disjoint _ 0 992 1184 96 h.stackRead.extent (by decide)
      (by change _ ≤ 1936; decide) p ⟨inside,hit⟩)
    (fun inside => regionSlices_disjoint _ 1184 96 1280 96 h.stackRead.extent (by decide)
      (by change _ ≤ 1936; decide) p ⟨hit,inside⟩))
  have wGen : LocalPoint s w 192 := ⟨keepGen.2.mpr genProduct.output.reduced, keepGen.1.symm ▸ genProduct.output.valid⟩
  obtain ⟨x,e₃,run₃,sum,n₃, traced₃⟩ := c.point_add_local curve ((past.append run₁).append run₂)
    keyProduct.pc keyProduct.state wGen keyProduct.output
  obtain ⟨t,e₄,run₄,normalized,n₄, traced₄⟩ := c.affine_local curve (((past.append run₁).append run₂).append run₃)
    sum.pc sum.state sum.output
  have vG : affine (pointAt v.mem (pointSlot s 192 96).base) =
      Secp256k1PointMul.scalarMul (affine generatorProjective) g := by
    have effect := genProduct.value
    change affine (pointAt v.mem (pointSlot s 192 96).base) =
      Secp256k1PointMul.scalarMul (affine (pointAt u.mem (pointSlot s 96 96).base)) (localWord s u 672) at effect
    rwa [generatorValue, first] at effect
  have wQ : affine (pointAt w.mem (pointSlot s 288 96).base) =
      Secp256k1PointMul.scalarMul (affine key) q := by
    have effect := keyProduct.value
    change affine (pointAt w.mem (pointSlot s 288 96).base) =
      Secp256k1PointMul.scalarMul (affine (pointAt v.mem (pointSlot s 0 96).base)) (localWord s v 704) at effect
    rwa [keepKey.1, keyValue, vQ] at effect
  have combined : affine (pointAt x.mem (pointSlot s 384 96).base) =
      verificationPoint (affine key) g q :=
    child_sum ⟨wGen.valid, (congrArg affine keepGen.1).trans vG⟩ ⟨keyProduct.output.valid,wQ⟩ sum.value
  have frame (p : Addr) (outside : ¬ (pointWork s).Contains p) (dest : ¬ (pointSlot s 192 352).Contains p) :
      t.mem.cells p = u.mem.cells p := by
    have avoids (off len : Nat) (lo : 192 ≤ off) (hi : off+len ≤ 544) :
        ¬ (pointSlot s off len).Contains p := fun hit => dest
      (regionSlice_subset _ (992+off) len 1184 352 h.stackRead.extent (by omega) (by omega)
        (by change _ ≤ 1936; decide) p hit)
    exact (normalized.frame p outside (avoids 480 64 (by decide) (by decide))).trans
      ((sum.frame p outside (avoids 384 96 (by decide) (by decide))).trans
        ((keyProduct.frame p outside (avoids 288 96 (by decide) (by decide))).trans
          (genProduct.frame p outside (avoids 192 96 (by decide) (by decide)))))
  refine ⟨t, _, ((run₁.append run₂).append run₃).append run₄,
    ⟨normalized.pc,normalized.state,?_,?_,frame⟩, ?_,
    ⟨v,w,x,e₁,e₂,e₃,e₄,traced₁,traced₂,traced₃,traced₄,rfl⟩⟩
  · exact (h.local_value 544 (by decide) (fun p hit => frame p
      (fun inside => regionSlices_disjoint _ 0 992 1536 32 h.stackRead.extent
        (by decide) (by change _ ≤ 1936; decide) p ⟨inside,hit⟩)
      (fun inside => regionSlices_disjoint _ 1184 352 1536 32 h.stackRead.extent
        (by decide) (by change _ ≤ 1936; decide) p ⟨inside,hit⟩))).trans rAt
  · intro positive
    rw [normalized.check r positive, combined]
  · simp only [List.length_append, n₁, n₂, n₃]
    unfold pointCost
    omega

theorem CallableEntry.compute_point {s u : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.generatorProduct.argumentOffset)
    (state : ScalarState s u) (curve : CurveConstants s)
    (gen : LocalPoint s u 96) (pub : LocalPoint s u 0) (key : Point FieldElement)
    (generatorValue : pointAt u.mem (pointSlot s 96 96).base = generatorProjective)
    (keyValue : pointAt u.mem (pointSlot s 0 96).base = key)
    {g q r : Nat} (first : localWord s u 672 = g) (second : localWord s u 704 = q)
    (rAt : localWord s u 544 = r) :
    ∃ t events, Replay (images s.pc) u events t ∧ ComputedPoint s u t key g q r ∧
      events.length ≤ pointCost := by
  obtain ⟨t,events,replay,result,bound,_⟩ :=
    c.compute_point_observed past pc state curve gen pub key generatorValue keyValue first second rAt
  exact ⟨t,events,replay,result,bound⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
