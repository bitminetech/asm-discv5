import Proofs.Discv5NodesRecordStage
import Requirements.Discv5CopyRISCV64

namespace Discv5.NodesRecord.RISCV64

open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open LeanRV64D Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion CodeLoaded input output
  pointer sourcePointer count link)

/-- Restrict the parent's RAM mapping and ordinary-byte permissions,
including physical alias exclusions, to the two copy spans. -/
theorem restrict_view {l : Layout} {f : Field} {p : Placement} {s : Machine} {base : Address}
    (v : l.Valid)
    (ram : LinuxBoundary p s (codeRegion base) l.output l.view) :
    LinuxBoundary p s (codeRegion base) (f.source l) (f.dest l) := by
  have src := (f.source_inside v).2
  have dst := (f.dest_inside v).2
  exact ⟨ram.user, ram.profile, ram.fetchRAM,
    fun t k f a h => ram.inputRAM t k f a (src a h),
    fun t k f a h => ram.addressUnmasked t k f a (src a h), ram.dataProfile,
    fun a h => ram.readGrant a (src a h),
    fun t k f a h => ram.storeRAM t k f a (dst a h), ram.execGrant,
    fun a h => ram.writeGrant a (dst a h), ram.codeOrdinary,
    fun a h => ram.inputOrdinary a (src a h), fun a h => ram.outputOrdinary a (dst a h),
    fun a b x y => ram.disjoint a b x (dst b y),
    fun a b x y => ram.buffersDisjoint a b (src a x) (dst b y),
    fun a b x y => ram.distinct a b (dst a x) (dst b y)⟩

theorem stage_entry {l : Layout} {f : Field} {p : Placement} {s : Machine} {base ret : Address}
    (v : l.Valid) (target : l.target = .riscv64)
    (pc : s.regs.get? .PC = some base) (dst : s.regs.get? .x10 = some (f.dest l).base)
    (src : s.regs.get? .x11 = some (f.source l).base)
    (len : s.regs.get? .x12 = some (BitVec.ofNat 64 f.width))
    (sp : s.regs.get? .x2 = some l.childSP) (ra : s.regs.get? .x1 = some ret)
    (image : CodeLoaded p base s) (fit : (codeRegion base).Valid)
    (text : (codeRegion base).Disjoint l.workspace) (aligned : base.toNat % 4 = 0)
    (outside : ¬ (codeRegion base).Contains ret) (returnAligned : Sail.BitVec.access ret 0 = 0#1)
    (returnExec : p.executable ret)
    (ram : LinuxBoundary p s (codeRegion base) l.output l.view) : Copy.RISCV64.Entry p base s := by
  have bound := f.dest_workspace v
  have n : (count s).toNat = f.width := by simp [count, len, f.length_word]
  have dstEq : output s = (f.dest l) := by rw [output, n, pointer, dst]; rfl
  have i : input s = (f.source l) := by rw [input, n, sourcePointer, src]; rfl
  have r : link s = ret := by simp [link, ra]
  refine ⟨image, pc, ?_, ?_, ?_, ?_, fit, ?_, ?_, ?_, ?_, aligned, ⟨l.childSP, sp, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [pointer, dst]; rfl
  · rw [sourcePointer, src]; rfl
  · rw [count, len]; rfl
  · rw [r]; exact ra
  · rw [i]; exact (f.source_inside v).1
  · rw [i,dstEq]; exact f.separate v
  · rw [dstEq]; exact bound.1
  · rw [dstEq]; exact fun a codeAt hit => text a codeAt (bound.2 a hit)
  · rw [Layout.child_alignment v, target]; rfl
  · rw [r]; exact returnAligned
  · rw [r]; exact returnExec
  · rw [r]; exact outside
  · rw [i,dstEq]; exact restrict_view (f := f) v ram

open Discv5.Copy.RISCV64 (virtualMemory inputBytes outputBacking)

private theorem stage_bytes (p : Placement) (s : Machine) (a : Address) (n : Nat) :
    inputBytes p s n a = observeBytes (virtualMemory p s) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [inputBytes, observe_succ, ih]

theorem stage_run (checked : Equal Copy.RISCV64.requirements) {l : Layout} {f : Field} {p : Placement}
    {base : Address} {s : Machine}
    (dst : pointer s = (f.dest l).base) (src : sourcePointer s = (f.source l).base)
    (len : (count s).toNat = f.width) (entry : Copy.RISCV64.Entry p base s) :
    ∃ t trace, Copy.RISCV64.Call base s t trace ∧ Copy.RISCV64.Kept s t ∧
      trace.length = Target.riscv64.copySteps f.width ∧
      (∀ a, ¬outputBacking p s a → t.mem[a]? = s.mem[a]?) ∧
      FieldWritten l f (virtualMemory p s) (virtualMemory p t) := by
  have termination := checked.termination
  have reference := checked.reference
  have safety := checked.memorySafety
  have abi := checked.abi
  simp only [Copy.RISCV64.requirements] at termination reference safety abi
  obtain ⟨t, trace, done, steps⟩ := (termination p base s entry).1
  have kept := (abi p base s t trace entry done).1
  have frame := (safety p base s t trace entry done).2.2.2.1
  have data := (reference p base s t trace entry done).1
  have extent : (output s).size = f.width := len
  rw [Copy.reference, Copy.RISCV64.disclosed, stage_bytes, stage_bytes, dst, src, extent,
    show (input s).size = f.width from len] at data
  rw [extent] at steps
  exact ⟨t, trace, done, kept, steps, frame, data⟩

end Discv5.NodesRecord.RISCV64
