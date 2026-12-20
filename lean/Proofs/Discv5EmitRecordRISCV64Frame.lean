import Proofs.Discv5EmitRecordRISCV64Fetch
import Proofs.Discv5ZeroRISCV64Presence

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_frame patch_word_outside)

def OwnsPhysical (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ addr, CanWrite p s addr ∧ physical = p.physical addr

structure Frame (p : Placement) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ physical, ¬ OwnsPhysical p s physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?
  present : Discv5.RISCV64.RegisterSlots s t

theorem Kept.refl (s : Machine) : Kept s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  ⟨fun r unchanged => (bc.registers r unchanged).trans (ab.registers r unchanged),
    bc.tags.trans ab.tags, bc.effects.trans ab.effects, bc.cycles.trans ab.cycles,
    bc.choices.trans ab.choices⟩

theorem Frame.refl (placement : Placement) (s : Machine) : Frame placement s s :=
  ⟨⟨.refl s, .refl _ _⟩, fun _ _ => rfl, .refl s⟩

theorem Frame.put {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : Register) (value : RegisterType r) (canWrite : volatile r = true) :
    Frame p s (put t r value) := by
  refine ⟨⟨frame.stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, frame.stable.2⟩, frame.outside, frame.present.write r value⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [canWrite] at unchanged

theorem Frame.writeWord {p : Placement} {s t : Machine} {actual : Nat} {base addr data : Address}
    (entry : Entry p actual s base) (frame : Frame p s t) (owned : ∀ i < 8, CanWrite p s (addr + BitVec.ofNat 64 i))
    (aligned : addr.toNat % 8 = 0) : Frame p s (patchWord t (p.physical addr) data) := by
  have back (i : Nat) (hi : i < 8) := entry.platform.contiguous addr owned aligned i hi
  have ram := patch_word_frame (s := t) (physical := p.physical addr) (value := data) (fun i hi => by
    rw [← back i hi]
    exact entry.platform.normal _ (owned i hi))
  have kept (indices : List Nat) (start : Machine) : Kept start (indices.foldl
      (fun m i => patchRAM m (p.physical addr + BitVec.ofNat 64 i) ((data >>> (8 * i)).setWidth 8)) start) := by
    induction indices generalizing start with
    | nil => exact .refl _
    | cons i tail ih =>
      have one : Kept start (patchRAM start (p.physical addr + BitVec.ofNat 64 i)
          ((data >>> (8 * i)).setWidth 8)) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      exact one.trans (ih _)
  refine ⟨⟨frame.stable.1.trans (kept _ _), frame.stable.2.trans ram⟩, ?_, frame.present⟩
  intro phys outside
  have same := patch_word_outside (s := t) (physical := p.physical addr) (value := data) (addr := phys)
    (fun i hi equal => outside ⟨addr + BitVec.ofNat 64 i, owned i hi, equal.trans (back i hi).symm⟩)
  exact same.trans (frame.outside _ outside)

theorem Frame.patch {p : Placement} {s t : Machine} {actual : Nat} {base addr data : Address}
    (entry : Entry p actual s base) (frame : Frame p s t) (span : Span (stack s) addr 8)
    (aligned : addr.toNat % 8 = 0) : Frame p s (patchWord t (p.physical addr) data) :=
  frame.writeWord entry (fun i hi => .inl (.inl (span i hi))) aligned

theorem read_unchanged {p : Placement} {s t : Machine} {actual : Nat} {base addr : Address}
    (entry : Entry p actual s base) (frame : Frame p s t)
    (readOnly : TextLoan base addr ∨ ReadOnly p s addr) :
    (view p t).byteAt addr = (view p s).byteAt addr := by
  have same := frame.outside (p.physical addr) (fun ⟨a, inside, eq⟩ =>
    entry.platform.readBlind addr a readOnly inside eq)
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) same

theorem caller_loaded {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (frame : Frame p s t) :
    Loaded (view p t) base := by
  intro i hi
  have own := body_span entry.callerValid (off := i) (width := 1) (by change i < 98 at hi; omega) 0 (by decide)
  exact (read_unchanged entry frame (.inl (.inl (by simpa using own)))).trans (entry.callerLoaded i hi)

theorem step_with_entry {p : Placement} {initial s updated : Machine} {actual : Nat} {base : Address} {site : Site}
    (entry : Entry p actual initial base) (frame : Frame p initial s) (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {resume : Address} (nextPC : updated.regs.get? .nextPC = some resume) :
    BodyReplay base (link initial) s [observed s (base + BitVec.ofNat 64 site.offset) site]
      (put updated .PC resume) := by
  obtain ⟨comp, pads⟩ := entry.platform.profile s frame.stable.1
  exact BodyReplay.step entry.callerValid entry.alignment (caller_loaded entry frame)
    (fun stop => entry.linkApart.1 (.inl stop)) comp pads
    (fun a n width span => (entry.platform.fetch s frame.stable a n width (fun i hi => .inl (span i hi))).ordinary)
    member pc effect nextPC

end Discv5.EmitRecord.RISCV64
