import Proofs.Discv5NodesRecordStage
import Proofs.Discv5NodesRecordARM64Copy
import Requirements.Discv5CopyARM64

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (allPerm_split Within)

private theorem stage_within {r : Region} {a : Address} (valid : r.Valid)
    (h : Within r.base r.size a) : r.Contains a := by
  obtain ⟨off, fit, rfl⟩ := h
  rw [Region.Contains, window_base valid fit]
  omega

theorem stage_entry {l : Layout} {f : Field} {s : State} (v : l.Valid) (target : l.target = .arm64)
    (live : s.status = .Running)
    (dst : s.readReg64 .x0 = (f.dest l).base) (src : s.readReg64 .x1 = (f.source l).base)
    (count : s.readReg64 .x2 = BitVec.ofNat 64 f.width) (sp : s.sp = l.childSP)
    (image : Copy.ARM64.ImageLoaded s.pc s.mem) (fit : Region.Valid ⟨s.pc,48⟩)
    (text : Region.Disjoint ⟨s.pc,48⟩ l.workspace)
    (outside : ¬ Region.Contains ⟨s.pc,48⟩ (s.readReg64 .lr))
    (returnAligned : (s.readReg64 .lr).toNat % 4 = 0)
    (returnExec : s.mem.canExec (s.readReg64 .lr) 4 = true)
    (read : s.mem.canRead l.output.base l.output.size = true)
    (write : s.mem.canWrite l.workspace.base l.workspace.size = true) : Copy.ARM64.Entry s := by
  have bound := f.dest_workspace v
  have input := f.source_inside v
  have n : Copy.ARM64.size s = f.width := by rw [Copy.ARM64.size, count, f.length_word]
  refine ⟨?_, fit, ?_, ?_, ?_, returnAligned, returnExec⟩
  · rw [n]
    refine ⟨⟨image, live, fun h => outside (stage_within fit h)⟩, n, ?_, ?_, ?_, ?_⟩
    · rw [dst]
      have whole : s.mem.canWrite l.view.base 104 = true :=
        subgrant (off := 13168) write (by have := v.workspaceRoom; omega)
      exact subgrant (off := f.offset) whole (by have := f.dest_fit; omega)
    · rw [src]
      exact ENREndpoint.ARM64.canRead_slice _ _ f.offset _ _ f.source_fit read
    · rw [dst]
      intro a code hit
      exact text a (stage_within fit code) (bound.2 a (stage_within bound.1 hit))
    · rw [src,dst]
      intro a source output
      exact f.separate v a (stage_within input.1 source) (stage_within bound.1 output)
  · rw [Copy.ARM64.source, src, n]
    exact input.1
  · rw [Copy.ARM64.destination, dst, n]
    exact bound.1
  · rw [sp, Layout.child_alignment v, target]
    rfl

private theorem stage_bytes (m : Memory) (a : Address) (n : Nat) :
    Copy.ARM64.readBytes m a n = observeBytes m.read8 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Copy.ARM64.readBytes, observe_succ, ih]
    rfl

theorem stage_run (checked : Equal Copy.ARM64.requirements) {l : Layout} {f : Field} {s : State}
    (v : l.Valid)
    (dst : Copy.ARM64.destination s = (f.dest l).base)
    (src : Copy.ARM64.source s = (f.source l).base) (count : Copy.ARM64.size s = f.width)
    (entry : Copy.ARM64.Entry s) :
    ∃ t trace, Copy.ARM64.Completed s t trace ∧ Copy.ARM64.kept t = Copy.ARM64.kept s ∧
      trace.length = Target.arm64.copySteps f.width ∧
      (∀ a, ¬(f.dest l).Contains a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ FieldWritten l f s.mem.read8 t.mem.read8 := by
  have termination := checked.termination
  unfold Copy.ARM64.requirements at termination
  obtain ⟨t, trace, done, _, steps, _⟩ := termination s entry
  have reference := checked.reference
  have safety := checked.memorySafety
  have abi := checked.abi
  simp only [Copy.ARM64.requirements] at reference safety abi
  obtain ⟨_, frame, perm⟩ := safety s t trace entry done
  have data := (reference s t trace entry done).2
  rw [Copy.reference, stage_bytes, stage_bytes, dst, src, count] at data
  rw [count] at steps
  rw [dst, count] at frame
  have stable (a : Address) (outside : ¬(f.dest l).Contains a) : t.mem.cells a = s.mem.cells a :=
    frame a (fun inside => outside (stage_within (f.dest_workspace v).1 inside))
  refine ⟨t, trace, done, (abi s t trace entry done).2, steps, stable, perm,
    data⟩

end Discv5.NodesRecord.ARM64
