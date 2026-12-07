import Proofs.Discv5BucketRISCV64Fetch

namespace Discv5.Bucket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.StoreBE.RISCV64 (patchRAM)

theorem Kept.refl (s : Machine) : Kept s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  ⟨fun r unchanged => (bc.registers r unchanged).trans (ab.registers r unchanged),
    bc.tags.trans ab.tags, bc.effects.trans ab.effects, bc.cycles.trans ab.cycles,
    bc.nondeterminism.trans ab.nondeterminism⟩

theorem Frame.refl (placement : Placement) (s : Machine) : Frame placement s s :=
  ⟨⟨.refl s, .refl _ _⟩, fun _ _ => rfl⟩

theorem Frame.put {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : Register) (value : RegisterType r) (canWrite : volatile r = true) :
    Frame p s (put t r value) := by
  refine ⟨⟨frame.stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, frame.stable.2⟩, frame.outside⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [canWrite] at unchanged

theorem Frame.patch {p : Placement} {s t : Machine} {base addr data : Address}
    (entry : Entry p s base) (frame : Frame p s t) (span : Span (stack s) addr 8)
    (aligned : addr.toNat % 8 = 0) : Frame p s (patchWord t (p.physical addr) data) := by
  have back (i : Nat) (hi : i < 8) := entry.platform.contiguous addr span aligned i hi
  have ram := patch_word_frame (s := t) (physical := p.physical addr) (value := data) (fun i hi => by
    rw [← back i hi]
    exact entry.platform.normal _ (span i hi))
  have kept (indices : List Nat) (start : Machine) : Kept start (indices.foldl
      (fun m i => patchRAM m (p.physical addr + BitVec.ofNat 64 i) ((data >>> (8 * i)).setWidth 8)) start) := by
    induction indices generalizing start with
    | nil => exact .refl _
    | cons i tail ih =>
      have one : Kept start (patchRAM start (p.physical addr + BitVec.ofNat 64 i)
          ((data >>> (8 * i)).setWidth 8)) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      exact one.trans (ih _)
  refine ⟨⟨frame.stable.1.trans (kept _ _), frame.stable.2.trans ram⟩, ?_⟩
  intro phys outside
  have same := patch_word_outside (s := t) (physical := p.physical addr) (value := data) (addr := phys)
    (fun i hi equal => outside ⟨addr + BitVec.ofNat 64 i, span i hi, equal.trans (back i hi).symm⟩)
  exact same.trans (frame.outside _ outside)

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, .Regidx 2, _) | .LOAD (imm, .Regidx 2, _, _, _) =>
    stackPointer s + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

inductive BodyReplay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : BodyReplay base stop s [] s
  | next {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : BodyReplay base stop t tail u) :
    BodyReplay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u

theorem BodyReplay.append {base stop : Address} {s t u : Machine} {head tail : List Access}
    (a : BodyReplay base stop s head t) (b : BodyReplay base stop t tail u) :
    BodyReplay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next site member pc inside fetched decoded retired _ ih =>
    exact .next site member pc inside fetched decoded retired (ih b)

theorem retire_at {place : Placement} {initial s updated : Machine} {base : Address} {site : Site}
    (entry : Entry place initial base) (frame : Frame place initial s) (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {resumeAt : Address} (nextPc : updated.regs.get? .nextPC = some resumeAt) :
    BodyReplay base (link initial) s [observed s (base + BitVec.ofNat 64 site.offset) site]
      (put updated .PC resumeAt) := by
  obtain ⟨comp, pads⟩ := entry.platform.profile s frame.stable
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
    have span := body_span entry.callerValid (off := site.offset) (width := 1)
      (by have := (geometry member).2.2; omega) 0 (by decide)
    have atSite : (callerCode base).Contains (base + BitVec.ofNat 64 site.offset) := by simpa using span
    exact entry.linkApart.1 (.inl (eq ▸ atSite))
  exact .next site member pc away fetch decode native (.done _)

theorem add_immediate {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (read : (rX_bits src).run s = .ok value s)
    (written : (wX_bits dst (value + imm.signExtend 64)).run s = .ok () t) :
    (executeScalar (.ITYPE (imm, src, dst, .ADDI))).run s = .ok (.Retire_Success ()) t := by
  simp only [executeScalar, Discv5.LogDistance.RISCV64.executeScalar, execute_ITYPE, run_bind, run_pure, read]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, written]
  rfl

theorem jump_link {s : Machine} (imm : BitVec 21) (pc fall : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (.JAL (imm, .Regidx 1))).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + imm.signExtend 64)) .x1 fall) := by
  have jump := permit_jump s (pc + imm.signExtend 64) aligned compressed
  simp only [executeScalar, Discv5.LogDistance.RISCV64.executeScalar, execute_JAL, get_next_pc, run_bind,
    run_read s .nextPC fall atNext, run_read s .PC pc atPC,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, jump]
  rfl

end Discv5.Bucket.RISCV64
