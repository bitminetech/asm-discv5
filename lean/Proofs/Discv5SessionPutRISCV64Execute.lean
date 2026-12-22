import Proofs.Discv5CopyRISCV64Presence
import Requirements.Discv5SessionPutRISCV64Boundary
import Proofs.Discv5SessionPutRISCV64Deterministic
import Proofs.Discv5SessionFindRISCV64Execute

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.SessionFind.RISCV64 (executeScalar volatile)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_frame patch_word_outside)

theorem ObserveFrame.refl (p : Placement) (s : Machine) : ObserveFrame p s s :=
  ⟨⟨.refl s, .refl _ _⟩, fun _ _ => rfl, fun _ h => h⟩

theorem ObserveFrame.put {p : Placement} {s t : Machine} (frame : ObserveFrame p s t)
    (r : Register) (value : RegisterType r) (canWrite : volatile r = true) :
    ObserveFrame p s (put t r value) := by
  refine ⟨⟨frame.1.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, frame.1.2⟩, frame.2,
    Discv5.RISCV64.RegistersPresent.write frame.present r value⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [canWrite] at unchanged

theorem ObserveFrame.patch {p : Placement} {s t : Machine} {base addr data : Address}
    (entry : Entry p s base) (frame : ObserveFrame p s t) (span : SpanOf (Writable p s) addr 8)
    (aligned : addr.toNat % 8 = 0) : ObserveFrame p s (patchWord t (p.physical addr) data) := by
  have contiguous (i : Nat) (hi : i < 8) := entry.platform.contiguous addr span aligned i hi
  have ram := patch_word_frame (s := t) (physical := p.physical addr) (value := data) (fun i hi => by
    rw [← contiguous i hi]
    exact entry.platform.ordinary _ (.inr (.inr (span i hi))))
  have kept (indices : List Nat) (start : Machine) : Discv5.SessionFind.RISCV64.Kept start
      (indices.foldl (fun m i => patchRAM m (p.physical addr + BitVec.ofNat 64 i)
        ((data >>> (8 * i)).setWidth 8)) start) := by
    induction indices generalizing start with
    | nil => exact .refl _
    | cons i tail ih =>
      have one : Discv5.SessionFind.RISCV64.Kept start
          (patchRAM start (p.physical addr + BitVec.ofNat 64 i) ((data >>> (8 * i)).setWidth 8)) :=
        ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      exact one.trans (ih _)
  refine ⟨⟨frame.1.1.trans (kept _ _), frame.1.2.trans ram⟩, ?_, frame.present⟩
  intro address outside
  have same := patch_word_outside (s := t) (physical := p.physical addr) (value := data) (addr := address)
    (fun i hi equal => outside ⟨addr + BitVec.ofNat 64 i, span i hi, (contiguous i hi).trans equal.symm⟩)
  exact same.trans (frame.2 _ outside)

theorem frame_byte {p : Placement} {s t : Machine} {base addr : Address}
    (entry : Entry p s base) (frame : ObserveFrame p s t)
    (untouched : InputCode base addr ∨ ImmutableData p s addr) :
    (view p t).byteAt addr = (view p s).byteAt addr := by
  have outside : ¬ OwnedPhysical p s (p.physical addr) :=
    fun ⟨_, writable, alias⟩ => entry.platform.immutable _ _ untouched writable alias.symm
  unfold view
  change (t.mem[(p.physical addr).toNat]?).getD 0 = (s.mem[(p.physical addr).toNat]?).getD 0
  rw [frame.2 _ outside]

theorem retire_at {p : Placement} {initial s updated : Machine} {base : Address} {site : Site}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s) (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {resumeAt : Address} (nextPc : updated.regs.get? .nextPC = some resumeAt) :
    Replay base (link initial) s [observed s (base + BitVec.ofNat 64 site.offset) site]
      (put updated .PC resumeAt) := by
  obtain ⟨comp, pads⟩ := entry.platform.profile s frame.1.1
  have loaded : Loaded (view p s) base := by
    intro i inside
    have span := body_span entry.callerValid (off := i) (width := 1)
      (by change i < 204 at inside; omega) 0 (by decide)
    have loc : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by simpa using span
    exact (frame_byte entry frame (.inl (.inl loc))).trans (entry.callerLoaded i inside)
  have fetched := actual_fetch entry.callerValid entry.aligned loaded comp
    (fun addr width shape span => entry.platform.fetchRAM s frame.1 addr width shape (.inl span)) member pc
  have decode := decoded s comp pads member
  have native : (retireDecoded site.encoding.width site.instr).run s =
      .ok true (put updated .PC resumeAt) := by
    have get_pc : (get_arch_pc ()).run s = .ok (base + BitVec.ofNat 64 site.offset) s :=
      run_read s .PC _ pc
    simp only [retireDecoded, run_bind, get_pc, run_next_pc, scalar_of_site member, effect,
      run_tick _ _ nextPc, run_pure]
  have away : s.regs.get? .PC ≠ some (link initial) := by
    intro stop
    have eq := Option.some.inj (pc.symm.trans stop)
    have span := body_span entry.callerValid (off := site.offset) (width := 1)
      (by have := (geometry member).2.1; change site.offset + 2 ≤ 204 at this; omega) 0 (by decide)
    have atSite : (callerCode base).Contains (base + BitVec.ofNat 64 site.offset) := by simpa using span
    exact entry.linkApart.1 (.inl (eq ▸ atSite))
  exact .next away (.parent site member pc fetched decode native) (.done _)

end Discv5.SessionPut.RISCV64
