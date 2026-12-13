import ImportedProofs.Secp256k1Verify.X86_64.ScalarChain
import ImportedProofs.Secp256k1Verify.X86_64.AddLocal
import ImportedProofs.Secp256k1Verify.X86_64.AffineLocal

namespace Discv5.Imported.Secp256k1Verify.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_subset)
open Secp256k1PointAdd (affine)
open Secp256k1PointDouble (Point FieldElement)
open Secp256k1PointAdd.X86_64 (pointAt)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def pointCost : Nat := 2 * (4 + Secp256k1PointMul.X86_64.instructionCount) +
  (4 + Secp256k1PointAdd.X86_64.instructionCount) +
  (3 + Discv5.Imported.Secp256k1PointAffine.X86_64.Bounds.maxSteps)

structure ComputedPoint (s u t : Cpu) (key : Point FieldElement) (g q r : Nat) : Prop where
  pc : t.rip = s.rip + 0x3db#64
  state : ScalarState s t
  signatureR : localWord s t 544 = r
  check : 0 < r →
    decide (localWord s t 480 % order = r) = checkPoint r (verificationPoint (affine key) g q)
  frame : ∀ p, ¬ (callWork s).Contains p → ¬ (pointSlot s 192 352).Contains p → t.mem.read p = u.mem.read p

attribute [local irreducible] Site.calledState Site.preparedState

def PointsTrace (s u : Cpu) (auth : Authority) (events : List Event) : Prop :=
  ∃ v w x e₁ e₂ e₃ e₄, PointMulTrace s u .generatorProduct e₁ ∧ PointMulTrace s v .keyProduct e₂ ∧
    PointAddTrace s w x e₃ ∧ AffineTrace s x auth e₄ ∧ events = ((e₁ ++ e₂) ++ e₃) ++ e₄

theorem Entry.compute_point_observed {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 Site.generatorProduct.argumentOffset)
    (state : ScalarState s u) (align : s.rip.toNat % 8 = 0) (constants : FieldConstants s)
    (gen : LocalPoint s u 96) (pub : LocalPoint s u 0) (key : Point FieldElement)
    (generatorValue : pointAt u.mem (pointSlot s 96 96).base = generatorProjective)
    (keyValue : pointAt u.mem (pointSlot s 0 96).base = key)
    {g q r : Nat} (first : localWord s u 672 = g) (second : localWord s u 704 = q)
    (rAt : localWord s u 544 = r) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ ComputedPoint s u t key g q r ∧
      events.length ≤ pointCost ∧ PointsTrace s u a events := by
  obtain ⟨v, e₁, run₁, genProduct, n₁, traced₁⟩ := h.point_mul_local .generatorProduct (by decide)
    past pc state align constants gen
  have apart (p : Val) (hit : (pointSlot s 0 96).Contains p) : ¬ (callWork s).Contains p :=
    fun inside => regionSlices_disjoint _ 0 920 920 96 h.stackRead.extent (by decide)
      (by change _ ≤ 1808; decide) p ⟨inside,hit⟩
  have keepKey := h.point_unchanged 0 (by decide) (fun p hit => genProduct.frame p (apart p hit)
    (fun inside => regionSlices_disjoint _ 920 96 1112 96 h.stackRead.extent (by decide)
      (by change _ ≤ 1808; decide) p ⟨hit,inside⟩))
  have vKey : LocalPoint s v 0 := ⟨keepKey.2.mpr pub.reduced, keepKey.1.symm ▸ pub.valid⟩
  have vQ : localWord s v 704 = q := (h.local_slice_value 704 (by decide) (fun p hit =>
    genProduct.frame p (fun inside => regionSlices_disjoint _ 0 920 1624 32 h.stackRead.extent
      (by decide) (by change _ ≤ 1808; decide) p ⟨inside,hit⟩)
      (fun inside => regionSlices_disjoint _ 1112 96 1624 32 h.stackRead.extent
        (by decide) (by change _ ≤ 1808; decide) p ⟨inside,hit⟩))).trans second
  obtain ⟨w, e₂, run₂, keyProduct, n₂, traced₂⟩ := h.point_mul_local .keyProduct (by decide)
    (past.append run₁) genProduct.pc genProduct.state align constants vKey
  have keepGen := h.point_unchanged 192 (by decide) (fun p hit => keyProduct.frame p
    (fun inside => regionSlices_disjoint _ 0 920 1112 96 h.stackRead.extent (by decide)
      (by change _ ≤ 1808; decide) p ⟨inside,hit⟩)
    (fun inside => regionSlices_disjoint _ 1112 96 1208 96 h.stackRead.extent (by decide)
      (by change _ ≤ 1808; decide) p ⟨hit,inside⟩))
  have wGen : LocalPoint s w 192 := ⟨keepGen.2.mpr genProduct.output.reduced, keepGen.1.symm ▸ genProduct.output.valid⟩
  obtain ⟨x,e₃,run₃,sum,n₃, traced₃⟩ := h.point_add_local ((past.append run₁).append run₂)
    keyProduct.pc keyProduct.state align constants wGen keyProduct.output
  obtain ⟨t,e₄,run₄,normalized,n₄, traced₄⟩ := h.affine_local (((past.append run₁).append run₂).append run₃)
    sum.pc sum.state constants sum.output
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
  have frame (p : Val) (outside : ¬ (callWork s).Contains p) (dest : ¬ (pointSlot s 192 352).Contains p) :
      t.mem.read p = u.mem.read p := by
    have avoids (off len : Nat) (lo : 192 ≤ off) (hi : off+len ≤ 544) :
        ¬ (pointSlot s off len).Contains p := fun hit => dest
      (regionSlice_subset _ (920+off) len 1112 352 h.stackRead.extent (by omega) (by omega)
        (by change _ ≤ 1808; decide) p hit)
    exact (normalized.frame p outside (avoids 480 64 (by decide) (by decide))).trans
      ((sum.frame p outside (avoids 384 96 (by decide) (by decide))).trans
        ((keyProduct.frame p outside (avoids 288 96 (by decide) (by decide))).trans
          (genProduct.frame p outside (avoids 192 96 (by decide) (by decide)))))
  refine ⟨t, _, ((run₁.append run₂).append run₃).append run₄,
    ⟨normalized.pc,normalized.state,?_,?_,frame⟩, ?_,
    ⟨v,w,x,e₁,e₂,e₃,e₄,traced₁,traced₂,traced₃,traced₄,rfl⟩⟩
  · exact (h.local_slice_value 544 (by decide) (fun p hit => frame p
      (fun inside => regionSlices_disjoint _ 0 920 1464 32 h.stackRead.extent
        (by decide) (by change _ ≤ 1808; decide) p ⟨inside,hit⟩)
      (fun inside => regionSlices_disjoint _ 1112 352 1464 32 h.stackRead.extent
        (by decide) (by change _ ≤ 1808; decide) p ⟨inside,hit⟩))).trans rAt
  · intro positive
    rw [normalized.check r positive, combined]
  · simp only [List.length_append, n₁, n₂, n₃]
    unfold pointCost
    omega

theorem Entry.compute_point {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 Site.generatorProduct.argumentOffset)
    (state : ScalarState s u) (align : s.rip.toNat % 8 = 0) (constants : FieldConstants s)
    (gen : LocalPoint s u 96) (pub : LocalPoint s u 0) (key : Point FieldElement)
    (generatorValue : pointAt u.mem (pointSlot s 96 96).base = generatorProjective)
    (keyValue : pointAt u.mem (pointSlot s 0 96).base = key)
    {g q r : Nat} (first : localWord s u 672 = g) (second : localWord s u 704 = q)
    (rAt : localWord s u 544 = r) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ ComputedPoint s u t key g q r ∧
      events.length ≤ pointCost := by
  obtain ⟨t,events,replay,result,bound,_⟩ :=
    h.compute_point_observed past pc state align constants gen pub key generatorValue keyValue first second rAt
  exact ⟨t,events,replay,result,bound⟩

end Discv5.Imported.Secp256k1Verify.X86_64
