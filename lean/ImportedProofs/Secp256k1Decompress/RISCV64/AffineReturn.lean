import ImportedProofs.Secp256k1Decompress.RISCV64.AffineEntry
import ImportedProofs.Secp256k1PointAffine.RISCV64.Bounds

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModPow.RISCV64 (read_word_of_agreement)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (observations)
open Secp256k1LiftX (liftX montgomeryPoint ProjectivePoint)
open Secp256k1LiftX.RISCV64 (outputPoint fetchRegion)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (callStack callOutput codeRegion xAddress yAddress
  xValue yValue zValue serial_actual Readable.slice WrapperEntry Sequence wrapperView)

structure AffineReturned (s out : CPU) (point : ProjectivePoint) : Prop where
  pc : out.pc = s.pc + 0x34#64
  sp : out.reg 2 = s.reg 2 - 272#64
  output : out.reg 18 = s.reg 11
  coordinates : ((readLimbs out.mem (out.reg 2 + 96#64)).value,
    (readLimbs out.mem (out.reg 2 + 128#64)).value) = (point.x, point.y)
  frame : ∀ p, ¬ (stack s).Contains p → out.mem.cells p = s.mem.cells p
  saved : ∀ i : Fin 13,
    out.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register

def stepBound : Nat := Secp256k1LiftX.RISCV64.stepBound + Secp256k1PointAffine.RISCV64.stepBound + 175

def AffineTrace (s : CPU) (events : List (List Access)) : Prop :=
  ∃ (t : CPU) (steps : List (List Access)) (child : WrapperEntry (affineEntry t))
    (states : Sequence (wrapperView (affineEntry t))), LiftReturned s t ∧ LiftTrace s t steps ∧
    t.reg 10 = 0#64 ∧ states.Pointers ∧
    events = ((steps ++ observations [reject] t) ++
      observations (affineArguments ++ [affineCall]) (reject.step t)) ++ states.trace child.scoped

attribute [local irreducible] affineEntry liftState in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem Entry.affine_return {s : CPU} {point : ProjectivePoint} (h : Entry s) (table : LiftTable s)
    (exponent : (readLimbs s.mem (s.pc + 0x2b18#64)).value = Secp256k1PointAffine.inverseExponent)
    (liftExec : ∀ r, s.mem.canExec (fetchRegion (s.pc + 0x1960#64) r).base
      (fetchRegion (s.pc + 0x1960#64) r).bytes = true)
    (affineExec : ∀ r, s.mem.canExec (codeRegion (s.pc + 0x2220#64) r).base
      (codeRegion (s.pc + 0x2220#64) r).bytes = true)
    (valid : liftX (inputTag s) (inputX s) = some point) :
    ∃ out steps, Replay (images s.pc) s steps out ∧ AffineReturned s out point ∧
      steps.length ≤ Secp256k1LiftX.RISCV64.stepBound + Secp256k1PointAffine.RISCV64.stepBound + 23 ∧ AffineTrace s steps := by
  obtain ⟨t, firstSteps, first, ret, firstBound, observed⟩ := h.lift_return table liftExec
  have accepted : t.reg 10 = 0#64 := by rw [ret.status, valid]; rfl
  let u := affineEntry t
  have ptr := affine_pointers ret accepted
  have r := affine_regions ptr
  have pointWords := ret.point point valid
  have resources := h.admit_affine table exponent affineExec first ret accepted pointWords
  have prior := h.affine_start ret accepted first
  obtain ⟨states, ptrs, out, child, result, _⟩ := serial_actual resources
  have linked : Replay (affineImages s.pc) u (states.trace resources.scoped) out := by
    unfold affineImages
    rw [← ptr.pc]
    exact child
  have both := prior.append (affine_replay linked)
  have sp := result.sp.trans ptr.sp
  have coords := result.coordinates
  obtain ⟨x,y,z⟩ := affine_coords ptr pointWords
  rw [x, y, z, affine_normalizes valid] at coords
  have xAt : xAddress u = out.reg 2 + 96#64 := by
    change u.reg 10 + 0#64 = _
    rw [BitVec.add_zero, show u.reg 10 = _ from ptr.xy, sp]
    bv_omega
  have yAt : yAddress u = out.reg 2 + 128#64 := by
    change u.reg 10 + 32#64 = _
    rw [show u.reg 10 = _ from ptr.xy, sp]
    bv_omega
  rw [xAt, yAt] at coords
  refine ⟨out, ((firstSteps ++ observations [reject] t) ++
    observations (affineArguments ++ [affineCall]) (reject.step t)) ++ states.trace resources.scoped,
    both, ⟨result.pc.trans ptr.lr, sp, (result.saved ⟨3, by decide⟩).trans ptr.output, coords, ?_, ?_⟩, ?_, ⟨t, firstSteps, resources, states, ret, observed, accepted, ptrs, rfl⟩⟩
  · intro p outside
    have offStack : ¬ (callStack u).Contains p := by
      rw [r.scratch]
      exact fun hit => outside (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 784; decide) p hit)
    have offOutput : ¬ (callOutput u).Contains p := by
      rw [r.xy]
      exact fun hit => outside (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 784; decide) p hit)
    have kept := result.frame p offStack offOutput
    rw [show u.mem = _ from ptr.memory] at kept
    exact kept.trans (h.lift_return_outside ret p outside)
  · intro i
    have save := Readable.slice h.stackRead 672 104 (by decide) (by decide : 672 + 104 ≤ 784)
    have same (p : Addr) (hit : (saveArea s).Contains p) : out.mem.cells p = t.mem.cells p := by
      have offStack : ¬ (callStack u).Contains p := by
        rw [r.scratch]
        exact fun localHit => regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide)
          (by change _ ≤ 784; decide) p ⟨localHit, hit⟩
      have offOutput : ¬ (callOutput u).Contains p := by
        rw [r.xy]
        exact fun localHit => regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide)
          (by change _ ≤ 784; decide) p ⟨localHit, hit⟩
      have kept := result.frame p offStack offOutput
      rw [show u.mem = _ from ptr.memory] at kept
      exact kept
    have word := read_word_of_agreement t.mem out.mem (saveArea s) save.extent same (8 * i.val)
      (by change _ ≤ 104; have := i.isLt; omega)
    rw [save_base] at word
    exact word.trans (h.lift_return_saved ret i)
  · simp only [List.length_append]
    have bound := states.trace_bound resources.scoped
    change firstSteps.length + 1 + 3 + (states.trace resources.scoped).length ≤ _
    omega

end Discv5.Imported.Secp256k1Decompress.RISCV64
