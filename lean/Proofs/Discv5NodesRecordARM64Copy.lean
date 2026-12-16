import Proofs.Discv5NodesRecordPayload
import Proofs.Discv5ENREndpointARM64Steps
import Requirements.Discv5CopyARM64

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (allPerm_split Within)

private theorem within_region {r : Region} {a : Address} (valid : r.Valid)
    (h : Within r.base r.size a) : r.Contains a := by
  obtain ⟨off, fit, rfl⟩ := h
  rw [Region.Contains, window_base valid fit]
  omega

theorem subgrant {m : Memory} {a : Address} {test : Option Perm → Bool} {n off width : Nat}
    (grant : m.allPerm test a n = true) (fits : off + width ≤ n) :
    m.allPerm test (a + BitVec.ofNat 64 off) width = true := by
  rw [show n = off + (width + (n - off - width)) by omega, allPerm_split (p := off)] at grant
  have tail := (Bool.and_eq_true_iff.mp grant).2
  rw [allPerm_split (p := width)] at tail
  exact (Bool.and_eq_true_iff.mp tail).1

/-- Both copy spans lie inside the workspace and have separate grants. -/
theorem copy_entry {l : Layout} {d : Descriptor l} {s : State} (v : l.Valid) (target : l.target = .arm64)
    (small : d.wire.size ≤ 300) (live : s.status = .Running)
    (dst : s.readReg64 .x0 = d.recordData.base) (src : s.readReg64 .x1 = d.inputSpan.base)
    (count : s.readReg64 .x2 = BitVec.ofNat 64 d.wire.size) (sp : s.sp = l.childSP)
    (image : Copy.ARM64.ImageLoaded s.pc s.mem) (fit : Region.Valid ⟨s.pc,48⟩)
    (text : Region.Disjoint ⟨s.pc,48⟩ l.workspace)
    (outside : ¬ Region.Contains ⟨s.pc,48⟩ (s.readReg64 .lr))
    (returnAligned : (s.readReg64 .lr).toNat % 4 = 0)
    (returnExec : s.mem.canExec (s.readReg64 .lr) 4 = true)
    (read : s.mem.canRead l.message.base l.message.size = true)
    (write : s.mem.canWrite l.workspace.base l.workspace.size = true) : Copy.ARM64.Entry s := by
  have bound := d.record_data_inside v small
  have input := d.input_payload v
  have n : Copy.ARM64.size s = d.wire.size := by rw [Copy.ARM64.size, count, d.source_count v]
  refine ⟨?_, fit, ?_, ?_, ?_, returnAligned, returnExec⟩
  · rw [n]
    refine ⟨⟨image, live, fun h => outside (within_region fit h)⟩, n, ?_, ?_, ?_, ?_⟩
    · rw [dst]
      have whole : s.mem.canWrite l.record.base 328 = true :=
        subgrant (off := 10688) write (by have := v.workspaceRoom; omega)
      exact subgrant (off := 24) whole (by omega)
    · rw [src]
      exact ENREndpoint.ARM64.canRead_slice _ _ (d.payload - prefixWidth d.length) _ _ d.input_fit read
    · rw [dst]
      intro a code hit
      exact text a (within_region fit code) (bound.2 a (within_region bound.1 hit))
    · rw [src,dst]
      intro a source output
      exact d.copy_separate v small a (within_region input.1 source) (within_region bound.1 output)
  · rw [Copy.ARM64.source, src, n]
    exact input.1
  · rw [Copy.ARM64.destination, dst, n]
    exact bound.1
  · rw [sp, Layout.child_alignment v, target]
    rfl

private theorem copy_bytes (m : Memory) (a : Address) (n : Nat) :
    Copy.ARM64.readBytes m a n = observeBytes m.read8 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Copy.ARM64.readBytes, observe_succ, ih]
    rfl

theorem copied (checked : Equal Copy.ARM64.requirements) {l : Layout} {d : Descriptor l} {s : State}
    (v : l.Valid) (small : d.wire.size ≤ 300)
    (header : Header l s.mem.read8 d.lengthWord) (event : WireBytes d s.mem.read8)
    (dst : Copy.ARM64.destination s = d.recordData.base)
    (src : Copy.ARM64.source s = d.inputSpan.base) (count : Copy.ARM64.size s = d.wire.size)
    (entry : Copy.ARM64.Entry s) :
    ∃ t trace, Copy.ARM64.Completed s t trace ∧ Copy.ARM64.kept t = Copy.ARM64.kept s ∧
      trace.length = Target.arm64.copySteps d.wire.size ∧
      (∀ a, ¬d.recordData.Contains a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ RecordAt (recordView l t.mem.read8) d.wire := by
  have termination := checked.termination
  unfold Copy.ARM64.requirements at termination
  obtain ⟨t, trace, done, _, steps, _⟩ := termination s entry
  have reference := checked.reference
  have safety := checked.memorySafety
  have abi := checked.abi
  simp only [Copy.ARM64.requirements] at reference safety abi
  obtain ⟨_, frame, perm⟩ := safety s t trace entry done
  have data := (reference s t trace entry done).2
  rw [Copy.reference, copy_bytes, copy_bytes, dst, src, count] at data
  rw [count] at steps
  rw [dst, count] at frame
  have stable (a : Address) (outside : ¬d.recordData.Contains a) : t.mem.cells a = s.mem.cells a :=
    frame a (fun inside => outside (within_region (d.record_data_inside v small).1 inside))
  refine ⟨t, trace, done, (abi s t trace entry done).2, steps, stable, perm,
    record_after_copy v header event ?_ data⟩
  intro a _ outside
  rw [Memory.read8, Memory.read8, stable a outside]

end Discv5.NodesRecord.ARM64
