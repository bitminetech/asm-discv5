import Proofs.Discv5RequestMessageRISCV64Fetch
import Proofs.Discv5MsgFinishRISCV64Execute
import Proofs.Discv5BucketRISCV64Restore

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.MsgFinish.RISCV64 (Kept volatile)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Bucket.RISCV64 (Placement patchWord patch_word_frame patch_word_outside savedGpr destination destination_type)

theorem saved_register (s : Machine) (i : Nat) (fits : i < 13) :
    savedGpr s i = (s.regs.get? (Discv5.Bucket.RISCV64.destination i)).map (cast (destination_type i)) := by
  have identity (h : Address = Address) (x : Option Address) : x = x.map (cast h) := by
    cases x <;> rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact identity _ _
  | _ + 13 => omega

theorem Frame.saved {p : Placement} {s t : Machine} (frame : Frame p s t) (i : Nat) (fits : i < 13)
    (available : ∃ value, savedGpr s i = some value) : ∃ value, savedGpr t i = some value := by
  obtain ⟨value, given⟩ := available
  have found := frame.present i fits (by rw [given]; rfl)
  cases known : savedGpr t i with
  | none => simp [known] at found
  | some actual => exact ⟨actual, rfl⟩

theorem Frame.refl (placement : Placement) (s : Machine) : Frame placement s s :=
  ⟨⟨.refl s, .refl _ _⟩, fun _ _ => rfl, fun _ _ h => h, fun _ h => h⟩

theorem Frame.put {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : Register) (value : RegisterType r) (canWrite : volatile r = true) :
    Frame p s (put t r value) := by
  refine ⟨⟨frame.stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, frame.stable.2⟩, frame.outside, ?_,
    Discv5.RISCV64.RegistersPresent.write frame.slots r value⟩
  · intro other unchanged
    apply read_put_other
    intro equal
    subst other
    simp [canWrite] at unchanged
  · intro i fits available
    rw [saved_register _ i fits]
    by_cases same : Discv5.Bucket.RISCV64.destination i = r
    · subst r
      rw [read_put]
      rfl
    · rw [read_put_other _ _ _ _ same, ← saved_register _ i fits]
      exact frame.present i fits available

theorem Frame.patch {p : Placement} {s t : Machine} {base addr data : Address}
    (entry : Entry p s base) (frame : Frame p s t) (span : Span (stack s) addr 8)
    (aligned : addr.toNat % 8 = 0) : Frame p s (patchWord t (p.physical addr) data) := by
  have back (i : Nat) (hi : i < 8) := entry.platform.contiguous addr 8 (.inr rfl)
    ⟨stack s, by simp [owned], span⟩ aligned i hi
  have ram := patch_word_frame (s := t) (physical := p.physical addr) (value := data) (fun i hi => by
    rw [← back i hi]
    exact entry.platform.ownedOrdinary _ ⟨stack s, by simp [owned], span i hi⟩)
  have kept (indices : List Nat) (start : Machine) : Kept start (indices.foldl
      (fun m i => patchRAM m (p.physical addr + BitVec.ofNat 64 i) ((data >>> (8 * i)).setWidth 8)) start) := by
    induction indices generalizing start with
    | nil => exact .refl _
    | cons i tail ih =>
      have one : Kept start (patchRAM start (p.physical addr + BitVec.ofNat 64 i)
          ((data >>> (8 * i)).setWidth 8)) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      exact one.trans (ih _)
  refine ⟨⟨frame.stable.1.trans (kept _ _), frame.stable.2.trans ram⟩, ?_, ?_, frame.slots⟩
  · intro phys outside
    have same := patch_word_outside (s := t) (physical := p.physical addr) (value := data) (addr := phys)
      (fun i hi equal => outside ⟨addr + BitVec.ofNat 64 i, ⟨stack s, by simp [owned], span i hi⟩, equal.trans (back i hi).symm⟩)
    exact same.trans (frame.outside _ outside)
  · intro i fits available
    exact frame.present i fits available

theorem CallerReplay.append {base stop : Address} {s t u : Machine} {head tail : List Access}
    (a : CallerReplay base stop s head t) (b : CallerReplay base stop t tail u) :
    CallerReplay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | step site member pc inside fetched decoded retired _ ih =>
    exact .step site member pc inside fetched decoded retired (ih b)

theorem retire_at {place : Placement} {initial s updated : Machine} {base : Address} {site : Site}
    (entry : Entry place initial base) (frame : Frame place initial s) (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {resumeAt : Address} (nextPc : updated.regs.get? .nextPC = some resumeAt) :
    CallerReplay base (link initial) s [observed s (base + BitVec.ofNat 64 site.offset) site]
      (put updated .PC resumeAt) := by
  obtain ⟨comp, pads⟩ := entry.platform.profile s frame.stable.1
  have fetch := actual_fetch entry frame member pc
  have decode := decoded s comp pads member
  have native : (retireDecoded site.encoding.width site.instr).run s =
      .ok true (put updated .PC resumeAt) := by
    have get_pc : (get_arch_pc ()).run s = .ok (base + BitVec.ofNat 64 site.offset) s :=
      run_read s .PC _ pc
    simp only [retireDecoded, run_bind, get_pc, run_next_pc, scalar_of_site member, effect,
      run_tick _ _ nextPc, run_pure]
  have away : base + BitVec.ofNat 64 site.offset ≠ link initial := by
    intro eq
    have span := body_span (base := base) (entry.codeValid _ (by simp [code])) (off := site.offset) (width := 1)
      (by have := (geometry member).2.1; change site.offset + 2 ≤ 182 at this; omega) 0 (by decide)
    have atSite : (callerCode base).Contains (base + BitVec.ofNat 64 site.offset) := by simpa using span
    exact entry.linkApart.1 ⟨callerCode base, by simp [code], eq ▸ atSite⟩
  exact .step site member pc away fetch decode native (.done _)

end Discv5.RequestMessage.RISCV64
