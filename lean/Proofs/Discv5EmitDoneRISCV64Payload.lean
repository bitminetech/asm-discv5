import Proofs.Discv5EmitDoneRISCV64ActionBranch

namespace Discv5.EmitDone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement add_immediate executeScalar patchWord word_regs)

set_option maxRecDepth 4096
set_option Elab.async false

def foundAddress (p : Placement) (s : Machine) : Address := (outputRegion p s).base + 48#64

def storedFound (p : Placement) (s t : Machine) (base : Address) : Machine :=
  put (patchWord (prepared base 21 t) (p.physical (foundAddress p s)) (foundValue s)) .PC (sitePC base 22)

theorem found_grant {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    Span (Discv5.Action.RISCV64.bufferLoan p s) (foundAddress p s) 8 ∧ (foundAddress p s).toNat % 8 = 0 := by
  obtain ⟨span, valid, aligned⟩ := action_output_grant entry fits
  have bound := valid
  change (outputRegion p s).base.toNat + 56 ≤ 2^64 at bound
  refine ⟨?_, Discv5.Action.RISCV64.aligned_offset (off := 48) (by omega) aligned (by decide)⟩
  intro i hi
  unfold foundAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact span (48 + i) (by unfold length; omega)

theorem store_found {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (sitePC base 21))
    (output : t.regs.get? .x10 = some (outputRegion p s).base)
    (found : t.regs.get? .x18 = some (foundValue s)) :
    BodyReplay base (link s) t [event base 21 (foundAddress p s)] (storedFound p s t base) ∧
      Frame p s (storedFound p s t base) := by
  let ready := prepared base 21 t
  have started := frame.put .nextPC (fallPC base 21) (by decide)
  obtain ⟨span, aligned⟩ := found_grant entry fits
  have own (i : Nat) (hi : i < 8) : CanWrite p s (foundAddress p s + BitVec.ofNat 64 i) := .inr (span i hi)
  have ram := entry.platform.writeWord ready started.stable _ own aligned
  have readOut : Gpr.x10.read ready = some (outputRegion p s).base :=
    (read_put_other _ .nextPC .x10 _ (by decide)).trans output
  have readFound : Gpr.x18.read ready = some (foundValue s) :=
    (read_put_other _ .nextPC .x18 _ (by decide)).trans found
  have effect : (Discv5.Bucket.RISCV64.executeScalar (siteAt 21).scalar).run ready =
      .ok (.Retire_Success ()) (patchWord ready (p.physical (foundAddress p s)) (foundValue s)) :=
    Discv5.Action.RISCV64.execute_store _ _ 48 ram aligned
      (Gpr.run_read ready .x10 _ readOut) rfl (Gpr.run_read ready .x18 _ readFound)
  have fall : fallPC base 21 = sitePC base 22 := by
    change base + 46#64 + 4#64 = base + 50#64
    rw [BitVec.add_assoc]
    rfl
  have next : (patchWord ready (p.physical (foundAddress p s)) (foundValue s)).regs.get? .nextPC = some (sitePC base 22) := by
    rw [word_regs, ← fall]
    exact read_put _ _ _
  have step := step_with_entry entry frame (site_mem 21) pc effect next
  have addr : effectiveAddress t (siteAt 21) = foundAddress p s := by
    change (t.regs.get? .x10).getD 0 + 48#64 = _
    rw [output]
    rfl
  have obs : observed t (sitePC base 21) (siteAt 21) = event base 21 (foundAddress p s) := by
    simp only [observed, event, addr]
  change BodyReplay base (link s) t [observed t (sitePC base 21) (siteAt 21)] _ at step
  rw [obs] at step
  exact ⟨step, ((started.writeWord entry own aligned).put .PC _ (by decide))⟩

def copyArguments (p : Placement) (s t : Machine) (base : Address) : Machine :=
  let out := writeAdvance base 22 t .x10 ((outputRegion p s).base + 16#64) (sitePC base 23)
  let src := writeAdvance base 23 out .x11 (targetPointer s) (sitePC base 24)
  writeAdvance base 24 src .x12 32 (sitePC base 25)

theorem copy_arguments {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (frame : Frame p s t) (pc : t.regs.get? .PC = some (sitePC base 22))
    (output : t.regs.get? .x10 = some (outputRegion p s).base)
    (source : t.regs.get? .x9 = some (targetPointer s)) :
    BodyReplay base (link s) t [event base 22, event base 23, event base 24] (copyArguments p s t base) ∧
      Frame p s (copyArguments p s t base) ∧
      (copyArguments p s t base).regs.get? .PC = some (sitePC base 25) := by
  let out := writeAdvance base 22 t .x10 ((outputRegion p s).base + 16#64) (sitePC base 23)
  let src := writeAdvance base 23 out .x11 (targetPointer s) (sitePC base 24)
  have pointer : Gpr.x10.read (prepared base 22 t) = some (outputRegion p s).base :=
    (read_put_other _ .nextPC .x10 _ (by decide)).trans output
  have addPointer : (executeScalar (siteAt 22).scalar).run (prepared base 22 t) =
      .ok (.Retire_Success ()) (Gpr.x10.write (prepared base 22 t) ((outputRegion p s).base + 16#64)) :=
    add_immediate 16 _ _ _ (Gpr.run_read _ _ _ pointer) (Gpr.run_write _ .x10 _)
  obtain ⟨a, outFrame⟩ := write_at (j := 23) entry frame pc .x10 _ 0 addPointer rfl rfl
  have sourceRead : Gpr.x9.read (prepared base 23 out) = some (targetPointer s) := by
    simp (config := {decide := true}) only [Gpr.read, out, writeAdvance, prepared, Gpr.write, read_put_other, source]
  have moveSource : (executeScalar (siteAt 23).scalar).run (prepared base 23 out) =
      .ok (.Retire_Success ()) (Gpr.x11.write (prepared base 23 out) (targetPointer s)) := by
    have read : (rX_bits (.Regidx 9#5)).run (prepared base 23 out) = .ok (targetPointer s) (prepared base 23 out) :=
      Gpr.run_read _ .x9 _ sourceRead
    change (execute_RTYPE (.Regidx 9) (.Regidx 0) (.Regidx 11) .ADD).run (prepared base 23 out) = _
    simp only [execute_RTYPE, run_bind, run_pure]
    erw [show (rX_bits (.Regidx 0#5)).run (prepared base 23 out) = .ok (0#64) (prepared base 23 out) from rfl]
    dsimp only
    erw [read]
    dsimp only
    rw [BitVec.zero_add]
    erw [show (wX_bits (.Regidx 11#5) (targetPointer s)).run (prepared base 23 out) =
      .ok () (Gpr.x11.write (prepared base 23 out) (targetPointer s)) from Gpr.run_write _ .x11 _]
    rfl
  obtain ⟨b, srcFrame⟩ := write_at (j := 24) entry outFrame (read_put _ _ _) .x11 _ 0 moveSource rfl rfl
  have setLength : (executeScalar (siteAt 24).scalar).run (prepared base 24 src) =
      .ok (.Retire_Success ()) (Gpr.x12.write (prepared base 24 src) 32) :=
    add_immediate 32 _ _ 0 (Gpr.run_read _ .zero 0 rfl) (Gpr.run_write _ .x12 _)
  obtain ⟨c, finalFrame⟩ := write_at (j := 25) entry srcFrame (read_put _ _ _) .x12 _ 0 setLength rfl rfl
  exact ⟨a.append (b.append c), finalFrame, read_put _ _ _⟩

end Discv5.EmitDone.RISCV64
