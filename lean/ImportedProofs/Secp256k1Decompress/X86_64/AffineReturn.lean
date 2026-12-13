import ImportedProofs.Secp256k1Decompress.X86_64.AffineEntry
import ImportedProofs.Secp256k1PointAffine.X86_64.Bounds

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Secp256k1LiftX (liftX montgomeryPoint ProjectivePoint)
open Secp256k1LiftX.X86_64 (outputPoint)
open Secp256k1PointAffine.X86_64 (ParentBorrow WrapperEntry callStack callInput callOutput callImage
  callReturn outputPair xValue yValue zValue scheduled nativeTrace)
open Secp256k1PointAffine.X86_64.Bounds (trace_bound)

theorem idle_serial {R : Type} {family : Family R} {a : Authority} {borrow : BorrowScope}
    {n : Nat} {s t : Cpu} {trace : List Event}
    (run : LinkedSchedule family a (idle borrow) n s trace t) : LinkedReplay family a s trace t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih => exact .step live fetched form seen grants ih

private theorem Entry.affine_borrow {s t : Cpu} {a : Authority} (h : Entry s a) (ptr : AffinePointers s t) :
    ParentBorrow (Secp256k1PointAffine.X86_64.scope (affineEntry t)) (scope s) := by
  have r := affine_regions ptr
  have scratch (p : Val) (hit : (callStack (affineEntry t)).Contains p) : (stack s).Contains p := by
    rw [r.scratch] at hit
    exact regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide) p hit
  have destination (p : Val) (hit : (callOutput (affineEntry t)).Contains p) : (stack s).Contains p := by
    rw [r.xy] at hit
    exact regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide) p hit
  refine ⟨?_, fun p hit => .inl (hit.elim (scratch p) (destination p))⟩
  intro p hit
  rcases hit with ((point | image | link) | frame | xy)
  · rw [r.point] at point
    exact .inr (.inl (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide) p point))
  · rw [r.image] at image
    exact .inl (.inr (.inl (regionSlice_inside _ _ _ h.image.extent (by change _ ≤ 0x2498; decide) p image)))
  · rw [r.link] at link
    exact .inr (.inl (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide) p link))
  · exact .inr (.inl (scratch p frame))
  · exact .inr (.inl (destination p xy))

structure AffineReturned (s t : Cpu) (pt : ProjectivePoint) : Prop where
  pc : t.rip = s.rip + 0x38#64
  sp : t.regs.get .rsp = s.regs.get .rsp - 216#64
  target : t.regs.get .rbp = s.regs.get .rsi
  live : t.ms = none
  values : ((Crypto.P256.ModMul.X86_64.readLimbs t.mem (t.regs.get .rsp + 96#64)).value,
    (Crypto.P256.ModMul.X86_64.readLimbs t.mem (t.regs.get .rsp + 128#64)).value) = (pt.x, pt.y)
  frame : ∀ p, ¬ (stack s).Contains p → t.mem.read p = s.mem.read p
  saved : ∀ i : Fin 6, t.mem.readSize .q (Crypto.HMACSHA256.X86_64.savedBase s
    + BitVec.ofNat 64 (Crypto.HMACSHA256.X86_64.savedOffset i)) = s.regs.get (savedReg i)

attribute [local irreducible] affineEntry liftState in
def AffineTrace (s : Cpu) (a : Authority) (events : List Event) : Prop :=
  ∃ (t : Cpu) (seen : List Event) (child : WrapperEntry (affineEntry t) a), LiftReturned s t ∧ LiftTrace s t a seen ∧
    t.regs.get .rax = 0#64 ∧
    events = ((seen ++ parentTrace dispatch t) ++ affineCallEvents (execute dispatch t)) ++ nativeTrace child

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem Entry.affine_return {s : Cpu} {a : Authority} {point : ProjectivePoint} (h : Entry s a)
    (rights : ScopedAuthority (scope s) a) (valid : liftX (inputTag s) (inputX s) = some point) :
    ∃ out events, LinkedReplay (family s.rip) a s events out ∧ AffineReturned s out point ∧
      events.length ≤ Secp256k1LiftX.X86_64.maxSteps + Secp256k1PointAffine.X86_64.Bounds.maxSteps + 17 ∧ AffineTrace s a events := by
  obtain ⟨t, firstEvents, first, ret, firstBound, observation⟩ := h.lift_return rights
  have accepted : t.regs.get .rax = 0#64 := by
    by_contra! other
    have result := ret.value
    rw [if_neg (show t.regs.get .rax ≠ 0 from other), valid, Option.map_some] at result
    contradiction
  have value : outputPoint (liftState s) t = montgomeryPoint point := by
    have result := ret.value
    rw [if_pos (show t.regs.get .rax = 0 from accepted), valid, Option.map_some] at result
    exact Option.some.inj result
  let u := affineEntry t
  have ptr := h.affine_pointers ret accepted
  have resources := h.admit_affine first ret accepted value
  have prior := h.affine_start ret accepted first
  obtain ⟨out, child, result, _⟩ := scheduled resources rights (h.affine_borrow ptr) (idle (scope s)) 0
  have real := idle_serial child
  have childLinked : LinkedReplay (Secp256k1PointAffine.X86_64.familyAt (s.rip + 0x1ce0#64))
      a u (nativeTrace resources) out := by
    rw [← ptr.pc]
    exact real
  have restoredSp : out.regs.get .rsp = s.regs.get .rsp - 216#64 := by
    rw [result.stack, show u.regs.get .rsp = _ from ptr.stack]
    bv_omega
  have xy : (callOutput u).base = out.regs.get .rsp + 96#64 := by
    change u.regs.get .rdi = _
    rw [show u.regs.get .rdi = _ from ptr.xy, restoredSp]
    bv_omega
  have xyHigh : (callOutput u).base + 32#64 = out.regs.get .rsp + 128#64 := by
    rw [xy, BitVec.add_assoc]
    rfl
  have actual := result.coordinates
  obtain ⟨x, y, z⟩ := h.affine_coordinates ptr value
  rw [x, y, z, affine_normalizes valid] at actual
  unfold outputPair at actual
  have points : ((Crypto.P256.ModMul.X86_64.readLimbs out.mem (out.regs.get .rsp + 96#64)).value,
      (Crypto.P256.ModMul.X86_64.readLimbs out.mem (out.regs.get .rsp + 128#64)).value) = (point.x, point.y) := by
    rw [xyHigh, xy] at actual
    exact actual
  have both := prior.append (affine_replay childLinked)
  refine ⟨out, ((firstEvents ++ parentTrace dispatch t) ++ affineCallEvents (execute dispatch t)) ++
    nativeTrace resources, both, ⟨result.pc.trans (h.affine_link ptr), restoredSp,
    (result.saved ⟨1, by decide⟩).trans ptr.savedOutput, result.live, points, ?_, ?_⟩, ?_, ⟨t, firstEvents, resources, ret, observation, accepted, rfl⟩⟩
  · intro p away
    by_cases writeOutput : (output s).Contains p
    · have r := affine_regions ptr
      have outsideScratch : ¬ (callStack u).Contains p := by
        rw [r.scratch]
        exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide) p hit)
      have outsideXy : ¬ (callOutput u).Contains p := by
        rw [r.xy]
        exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide) p hit)
      refine (result.frame p (.inr (.inr writeOutput)) outsideScratch outsideXy).trans ?_
      exact (h.affine_keeps ptr p (fun slot =>
        away (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide) p slot))).trans
          (h.lift_return_outside ret p away)
    · exact both.keeps_unwritable p (fun permission => (rights.write p permission).elim away writeOutput)
  · intro i
    have r := affine_regions ptr
    have inside (p : Val) (hit : (saveRegion s).Contains p) : out.mem.read p = t.mem.read p := by
      have outsideScratch : ¬ (callStack u).Contains p := by
        rw [r.scratch]
        exact fun inScratch => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _
          h.stackRead.extent (by decide) (by change _ ≤ 656; decide) p ⟨inScratch, hit⟩
      have outsideXy : ¬ (callOutput u).Contains p := by
        rw [r.xy]
        exact fun inXy => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _
          h.stackRead.extent (by decide) (by change _ ≤ 656; decide) p ⟨inXy, hit⟩
      have valid := Crypto.HMACSHA256.regionSlice_inside (stack s) 608 48 h.stackRead.extent (by change _ ≤ 656; decide)
      refine (result.frame p (.inr (.inl (valid p hit))) outsideScratch outsideXy).trans ?_
      exact h.affine_keeps ptr p (fun slot => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _
        h.stackRead.extent (by decide) (by change _ ≤ 656; decide) p ⟨slot, hit⟩)
    let readable := Secp256k1PointAffine.X86_64.Readable.slice h.stackRead 608 48 (by decide : 608 + 48 ≤ 656)
    let off := Crypto.HMACSHA256.X86_64.savedOffset i
    have fits : off + 8 ≤ 48 := by
      unfold off Crypto.HMACSHA256.X86_64.savedOffset
      have := i.isLt
      omega
    have word := Crypto.P256.ModPow.X86_64.read_word_of_agreement t.mem out.mem (saveRegion s)
      readable.extent inside off fits
    rw [save_base] at word
    exact word.trans (h.lift_return_saved ret i)
  · simp only [List.length_append, parent_trace_length]
    have tail := trace_bound resources
    change firstEvents.length + 2 + (affineCallEvents (execute dispatch t)).length + _ ≤ _
    have overhead : (affineCallEvents (execute dispatch t)).length = 3 := by
      unfold affineCallEvents
      rw [List.length_append, parent_trace_length]
      rfl
    omega

end Discv5.Imported.Secp256k1Decompress.X86_64
