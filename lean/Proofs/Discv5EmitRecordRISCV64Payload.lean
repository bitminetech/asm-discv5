import Proofs.Discv5EmitRecordRISCV64ActionBranch

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement add_immediate executeScalar patchWord word_regs)

set_option maxRecDepth 4096
set_option Elab.async false

def publishedLengthAddress (p : Placement) (s : Machine) : Address := (outputRegion p s).base + 16#64

def storedLength (p : Placement) (s t : Machine) (base : Address) : Machine :=
  put (patchWord (prepared base 22 t) (p.physical (publishedLengthAddress p s)) (lengthWord p s)) .PC (sitePC base 23)

theorem length_grant {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    Span (Discv5.Action.RISCV64.bufferLoan p s) (publishedLengthAddress p s) 8 ∧ (publishedLengthAddress p s).toNat % 8 = 0 := by
  obtain ⟨span, valid, aligned⟩ := action_output_grant entry fits
  have bound := valid
  change (outputRegion p s).base.toNat + allocationSize p s ≤ 2^64 at bound
  refine ⟨?_, Discv5.Action.RISCV64.aligned_offset (off := 16) (by have enough := (allocation_bounds entry).1; omega) aligned (by decide)⟩
  intro i hi
  unfold publishedLengthAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact span (16 + i) (by have enough := (allocation_bounds entry).1; omega)

theorem store_length {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (sitePC base 22))
    (output : t.regs.get? .x10 = some (outputRegion p s).base)
    (cached : t.regs.get? .x18 = some (lengthWord p s)) :
    BodyReplay base (link s) t [event base 22 (publishedLengthAddress p s)] (storedLength p s t base) ∧
      Frame p s (storedLength p s t base) := by
  let ready := prepared base 22 t
  have started := frame.put .nextPC (fallPC base 22) (by decide)
  obtain ⟨span, aligned⟩ := length_grant entry fits
  have own (i : Nat) (hi : i < 8) : CanWrite p s (publishedLengthAddress p s + BitVec.ofNat 64 i) := .inr (span i hi)
  have ram := entry.platform.writeWord ready started.stable _ own aligned
  have readOut : Gpr.x10.read ready = some (outputRegion p s).base :=
    (read_put_other _ .nextPC .x10 _ (by decide)).trans output
  have readFound : Gpr.x18.read ready = some (lengthWord p s) :=
    (read_put_other _ .nextPC .x18 _ (by decide)).trans cached
  have effect : (Discv5.Bucket.RISCV64.executeScalar (siteAt 22).scalar).run ready =
      .ok (.Retire_Success ()) (patchWord ready (p.physical (publishedLengthAddress p s)) (lengthWord p s)) :=
    Discv5.Action.RISCV64.execute_store _ _ 16 ram aligned
      (Gpr.run_read ready .x10 _ readOut) rfl (Gpr.run_read ready .x18 _ readFound)
  have fall : fallPC base 22 = sitePC base 23 := by
    change base + 52#64 + 4#64 = base + 56#64
    rw [BitVec.add_assoc]
    rfl
  have next : (patchWord ready (p.physical (publishedLengthAddress p s)) (lengthWord p s)).regs.get? .nextPC = some (sitePC base 23) := by
    rw [word_regs, ← fall]
    exact read_put _ _ _
  have step := step_with_entry entry frame (site_mem 22) pc effect next
  have addr : effectiveAddress t (siteAt 22) = publishedLengthAddress p s := by
    change (t.regs.get? .x10).getD 0 + 16#64 = _
    rw [output]
    rfl
  have obs : observed t (sitePC base 22) (siteAt 22) = event base 22 (publishedLengthAddress p s) := by
    simp only [observed, event, addr]
  change BodyReplay base (link s) t [observed t (sitePC base 22) (siteAt 22)] _ at step
  rw [obs] at step
  exact ⟨step, ((started.writeWord entry own aligned).put .PC _ (by decide))⟩

def copyArguments (p : Placement) (s t : Machine) (base : Address) : Machine :=
  let out := writeAdvance base 23 t .x10 ((outputRegion p s).base + 24#64) (sitePC base 24)
  let src := writeAdvance base 24 out .x11 (input p s).base (sitePC base 25)
  writeAdvance base 25 src .x12 (lengthWord p s) (sitePC base 26)

theorem copy_arguments {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (frame : Frame p s t) (pc : t.regs.get? .PC = some (sitePC base 23))
    (output : t.regs.get? .x10 = some (outputRegion p s).base)
    (source : t.regs.get? .x9 = some (stateAddress p s))
    (cached : t.regs.get? .x18 = some (lengthWord p s)) :
    BodyReplay base (link s) t [event base 23, event base 24, event base 25] (copyArguments p s t base) ∧
      Frame p s (copyArguments p s t base) ∧
      (copyArguments p s t base).regs.get? .PC = some (sitePC base 26) := by
  let out := writeAdvance base 23 t .x10 ((outputRegion p s).base + 24#64) (sitePC base 24)
  let src := writeAdvance base 24 out .x11 (input p s).base (sitePC base 25)
  have pointer : Gpr.x10.read (prepared base 23 t) = some (outputRegion p s).base :=
    (read_put_other _ .nextPC .x10 _ (by decide)).trans output
  have addPointer : (executeScalar (siteAt 23).scalar).run (prepared base 23 t) =
      .ok (.Retire_Success ()) (Gpr.x10.write (prepared base 23 t) ((outputRegion p s).base + 24#64)) :=
    add_immediate 24 _ _ _ (Gpr.run_read _ _ _ pointer) (Gpr.run_write _ .x10 _)
  obtain ⟨a, outFrame⟩ := write_at (j := 24) entry frame pc .x10 _ 0 addPointer rfl rfl
  have sourceRead : Gpr.x9.read (prepared base 24 out) = some (stateAddress p s) := by
    simp (config := {decide := true}) only [Gpr.read, out, writeAdvance, prepared, Gpr.write, read_put_other, source]
  have moveSource : (executeScalar (siteAt 24).scalar).run (prepared base 24 out) =
      .ok (.Retire_Success ()) (Gpr.x11.write (prepared base 24 out) (input p s).base) :=
    add_immediate 192 _ _ _ (Gpr.run_read _ _ _ sourceRead) (Gpr.run_write _ .x11 _)
  obtain ⟨b, srcFrame⟩ := write_at (j := 25) entry outFrame (read_put _ _ _) .x11 _ 0 moveSource rfl rfl
  let ready := prepared base 25 src
  have cachedRead : Gpr.x18.read ready = some (lengthWord p s) := by
    simp (config := {decide := true}) only [Gpr.read, ready, src, out, writeAdvance, prepared, Gpr.write, read_put_other, cached]
  have setLength : (executeScalar (siteAt 25).scalar).run ready =
      .ok (.Retire_Success ()) (Gpr.x12.write ready (lengthWord p s)) := by
    have read := Gpr.run_read ready .x18 _ cachedRead
    change (execute_RTYPE (.Regidx 18) (.Regidx 0) (.Regidx 12) .ADD).run ready = _
    simp only [execute_RTYPE, run_bind, run_pure]
    erw [show (rX_bits (.Regidx 0#5)).run ready = .ok (0#64) ready from rfl]
    dsimp only
    erw [read]
    dsimp only
    rw [BitVec.zero_add]
    erw [show (wX_bits (.Regidx 12#5) (lengthWord p s)).run ready =
      .ok () (Gpr.x12.write ready (lengthWord p s)) from Gpr.run_write _ .x12 _]
    rfl
  obtain ⟨c, finalFrame⟩ := write_at (j := 26) entry srcFrame (read_put _ _ _) .x12 _ 0 setLength rfl rfl
  exact ⟨a.append (b.append c), finalFrame, read_put _ _ _⟩

end Discv5.EmitRecord.RISCV64
