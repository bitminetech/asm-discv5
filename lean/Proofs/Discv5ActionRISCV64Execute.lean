import Proofs.Discv5ActionRISCV64Fetch

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement Access patchWord patch_word_frame patch_word_outside)
open Discv5.StoreBE.RISCV64 (patchRAM)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem Kept.refl (s : Machine) : Kept s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  ⟨fun r unchanged => (bc.registers r unchanged).trans (ab.registers r unchanged),
    bc.tags.trans ab.tags, bc.effects.trans ab.effects, bc.cycles.trans ab.cycles, bc.choices.trans ab.choices⟩

theorem Frame.refl (p : Placement) (s : Machine) : Frame p s s :=
  ⟨⟨.refl s, .refl _ _⟩, fun _ _ => rfl, .refl s⟩

theorem Frame.put {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : Register) (value : RegisterType r) (writes : volatile r = true) : Frame p s (put t r value) := by
  refine ⟨⟨frame.stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, frame.stable.2⟩, frame.outside, frame.present.write r value⟩
  intro other unchanged
  apply read_put_other
  intro eq
  subst other
  simp [writes] at unchanged

theorem Frame.write {p : Placement} {s t : Machine} {base a w : Address} {extent : Nat}
    (entry : Entry p extent s base) (frame : Frame p s t)
    (owned : ∀ i < 8, CanWrite p s (a + BitVec.ofNat 64 i)) (aligned : a.toNat % 8 = 0) :
    Frame p s (patchWord t (p.physical a) w) := by
  have back (i : Nat) (fit : i < 8) := entry.platform.contiguous a owned aligned i fit
  have ram := patch_word_frame (s := t) (physical := p.physical a) (value := w) (fun i fit => by
    rw [← back i fit]
    exact entry.platform.normal _ (owned i fit))
  have kept (indices : List Nat) (start : Machine) :
      Kept start (indices.foldl
        (fun m i => patchRAM m (p.physical a + BitVec.ofNat 64 i) ((w >>> (8 * i)).setWidth 8)) start) := by
    induction indices generalizing start with
    | nil => exact .refl _
    | cons i tail ih =>
      have one : Kept start (patchRAM start (p.physical a + BitVec.ofNat 64 i)
          ((w >>> (8 * i)).setWidth 8)) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      exact one.trans (ih _)
  refine ⟨⟨frame.stable.1.trans (kept _ _), frame.stable.2.trans ram⟩, ?_, frame.present⟩
  intro phys outside
  have same := patch_word_outside (s := t) (physical := p.physical a) (value := w) (addr := phys)
    (fun i hi eq => outside ⟨a + BitVec.ofNat 64 i, owned i hi, eq.trans (back i hi).symm⟩)
  exact same.trans (frame.outside _ outside)

def datum (s : Machine) : regidx → Address
  | .Regidx 2 => (s.regs.get? .x2).getD 0
  | .Regidx 19 => (s.regs.get? .x19).getD 0
  | .Regidx 20 => (s.regs.get? .x20).getD 0
  | .Regidx 26 => (s.regs.get? .x26).getD 0
  | _ => 0

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, reg, _) | .LOAD (imm, reg, _, _, _) => datum s reg + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  Discv5.Bucket.RISCV64.observe pc site (effectiveAddress s site)

inductive Replay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | next {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
    Replay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u

theorem Replay.append {base stop : Address} {s t u : Machine} {head tail : List Access}
    (a : Replay base stop s head t) (b : Replay base stop t tail u) : Replay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next site member pc inside fetched decoded retired _ ih =>
    exact .next site member pc inside fetched decoded retired (ih b)

def siteAt (i : Fin 49) : Site := sites[i.val]'(by exact i.isLt)
theorem site_mem (i : Fin 49) : siteAt i ∈ sites := List.getElem_mem i.isLt

theorem retire_at {place : Placement} {initial s updated : Machine} {base : Address} {site : Site} {extent : Nat}
    (entry : Entry place extent initial base) (frame : Frame place initial s) (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {destination : Address} (nextPC : updated.regs.get? .nextPC = some destination) :
    Replay base (link initial) s [observed s (base + BitVec.ofNat 64 site.offset) site]
      (put updated .PC destination) := by
  obtain ⟨compressed, pads⟩ := entry.platform.profile s frame.stable.1
  have fetch := actual_fetch entry frame member pc
  have decode := decoded s compressed pads member
  have native : (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC destination) := by
    have getPC : (get_arch_pc ()).run s = .ok (base + BitVec.ofNat 64 site.offset) s := run_read s .PC _ pc
    simp only [retireDecoded, run_bind, getPC, run_next_pc, scalar_of_site member, effect,
      run_tick _ _ nextPC, run_pure]
  have away : base + BitVec.ofNat 64 site.offset ≠ link initial := by
    intro eq
    have span := body_span entry.callerValid (off := site.offset) (width := 1)
      (by have := (geometry member).2.2; omega) 0 (by decide)
    have atSite : (callerCode base).Contains (base + BitVec.ofNat 64 site.offset) := by simpa using span
    exact entry.linkApart.1 (.inl (eq ▸ atSite))
  exact .next site member pc away fetch decode native (.done _)

end Discv5.Action.RISCV64
