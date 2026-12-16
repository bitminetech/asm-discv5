import Proofs.Discv5NodesRecordStage
import Requirements.Discv5CopyX86_64

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (Grants code source destination stack continuation)

theorem stage_entry {l : Layout} {f : Field} {s : Cpu} {g : Grants}
    (v : l.Valid) (target : l.target = .x86_64)
    (live : s.ms = none) (clear : s.flags.df = false)
    (dst : s.regs.rdi = (f.dest l).base) (src : s.regs.rsi = (f.source l).base)
    (count : s.regs.rdx = BitVec.ofNat 64 f.width) (sp : s.regs.rsp = l.childSP)
    (image : Copy.X86_64.ImageLoaded s.rip s.mem) (fit : (code s).Valid)
    (text : (code s).Disjoint l.workspace)
    (outside : ¬ (code s).Contains (continuation s))
    (canonicalReturn : canonical (continuation s) = true)
    (returnExec : g.executable (continuation s))
    (exec : ∀ a, (code s).Contains a → g.executable a)
    (read : ∀ a, l.output.Contains a → g.readable a)
    (readStack : ∀ a, l.stack.Contains a → g.readable a)
    (write : ∀ a, l.workspace.Contains a → g.writable a) : Copy.X86_64.Entry g s := by
  have bound := f.dest_workspace v
  have input := f.source_inside v
  have link := (Layout.stack_partition v).2.1
  have n : s.regs.rdx.toNat = f.width := by rw [count, f.length_word]
  have dstEq : destination s = (f.dest l) := by rw [destination, dst, n]; rfl
  have i : Copy.X86_64.source s = (f.source l) := by rw [Copy.X86_64.source, src, n]; rfl
  have k : stack s = l.link := by rw [stack, sp, Layout.link, target]; rfl
  refine ⟨image, live, clear, fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, canonicalReturn, outside,
    returnExec, exec, ?_, ?_, ?_⟩
  · rw [i]; exact input.1
  · rw [dstEq]; exact bound.1
  · rw [k]; exact link.1
  · rw [i,dstEq]; exact f.separate v
  · rw [dstEq]; exact fun a codeAt found => text a codeAt (bound.2 a found)
  · rw [k,dstEq]; exact link.apart bound (opposite v.workspaceStack)
  · rw [sp, Layout.child_alignment v, target]; rfl
  · rw [i]; exact fun a h => read a (input.2 a h)
  · rw [k]; exact fun a h => readStack a (link.2 a h)
  · rw [dstEq]; exact fun a h => write a (bound.2 a h)

private theorem stage_bytes (m : Mem) (a : Val) (n : Nat) :
    Copy.X86_64.readBytes m a n = observeBytes m.read a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Copy.X86_64.readBytes, observe_succ, ih]; rfl

theorem stage_run (checked : Equal Copy.X86_64.requirements) {l : Layout} {f : Field} {g : Grants} {s : Cpu}
    (dst : s.regs.rdi = (f.dest l).base) (src : s.regs.rsi = (f.source l).base)
    (count : s.regs.rdx.toNat = f.width) (entry : Copy.X86_64.Entry g s) :
    ∃ t trace, Copy.X86_64.Completed s t trace ∧ Copy.X86_64.kept t = Copy.X86_64.kept s ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ trace.length = Target.x86_64.copySteps f.width ∧
      (∀ a, ¬(f.dest l).Contains a → t.mem.read a = s.mem.read a) ∧
      FieldWritten l f s.mem.read t.mem.read := by
  have termination := checked.termination
  have reference := checked.reference
  have safety := checked.memorySafety
  have abi := checked.abi
  simp only [Copy.X86_64.requirements] at termination reference safety abi
  obtain ⟨t, trace, done, live, steps⟩ := (termination g s entry).1
  obtain ⟨kept, sp, _⟩ := abi g s t trace entry done
  have frame := (safety g s t trace entry done).2
  have data := (reference g s t trace entry done).1
  rw [Copy.reference, stage_bytes, stage_bytes, dst, src, count] at data
  rw [count] at steps
  rw [show destination s = (f.dest l) by rw [destination, dst, count]; rfl] at frame
  exact ⟨t, trace, done, kept, sp, live, steps, frame,
    data⟩

end Discv5.NodesRecord.X86_64
