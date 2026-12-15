import Proofs.Discv5OnAddNodePayload
import Requirements.Discv5CopyX86_64

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (Grants code source destination stack continuation)

theorem copy_entry {l : Layout} {s : Cpu} {g : Grants}
    (v : l.Valid) (target : l.target = .x86_64) (small : l.wire.size ≤ 300)
    (live : s.ms = none) (clear : s.flags.df = false)
    (dst : s.regs.rdi = l.recordData.base) (src : s.regs.rsi = l.payload.base)
    (count : s.regs.rdx = BitVec.ofNat 64 l.wire.size) (sp : s.regs.rsp = l.childSP)
    (image : Copy.X86_64.ImageLoaded s.rip s.mem) (fit : (code s).Valid)
    (text : (code s).Disjoint l.workspace)
    (outside : ¬ (code s).Contains (continuation s))
    (canonicalReturn : canonical (continuation s) = true)
    (returnExec : g.executable (continuation s))
    (exec : ∀ a, (code s).Contains a → g.executable a)
    (read : ∀ a, l.event.Contains a → g.readable a)
    (readStack : ∀ a, l.stack.Contains a → g.readable a)
    (write : ∀ a, l.workspace.Contains a → g.writable a) : Copy.X86_64.Entry g s := by
  have bound := Layout.record_data_inside v small
  have input := Layout.event_payload v
  have link := (Layout.stack_partition v).2.1
  have n : s.regs.rdx.toNat = l.wire.size := by rw [count, Layout.source_count v]
  have d : destination s = l.recordData := by rw [destination, dst, n]; rfl
  have i : source s = l.payload := by rw [source, src, n]; rfl
  have k : stack s = l.link := by rw [stack, sp, Layout.link, target]; rfl
  refine ⟨image, live, clear, fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, canonicalReturn, outside,
    returnExec, exec, ?_, ?_, ?_⟩
  · rw [i]; exact input.1
  · rw [d]; exact bound.1
  · rw [k]; exact link.1
  · rw [i,d]; exact Layout.copy_separate v small
  · rw [d]; exact fun a codeAt found => text a codeAt (bound.2 a found)
  · rw [k,d]; exact link.apart bound (opposite v.workspaceStack)
  · rw [sp, Layout.child_alignment v, target]; rfl
  · rw [i]; exact fun a h => read a (input.2 a h)
  · rw [k]; exact fun a h => readStack a (link.2 a h)
  · rw [d]; exact fun a h => write a (bound.2 a h)

private theorem copy_bytes (m : Mem) (a : Val) (n : Nat) :
    Copy.X86_64.readBytes m a n = observeBytes m.read a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Copy.X86_64.readBytes, observe_succ, ih]; rfl

theorem copied (checked : Equal Copy.X86_64.requirements) {l : Layout} {g : Grants} {s : Cpu}
    (v : l.Valid) (header : Header l s.mem.read) (event : EventBytes l s.mem.read)
    (dst : s.regs.rdi = l.recordData.base) (src : s.regs.rsi = l.payload.base)
    (count : s.regs.rdx.toNat = l.wire.size) (entry : Copy.X86_64.Entry g s) :
    ∃ t trace, Copy.X86_64.Completed s t trace ∧ Copy.X86_64.kept t = Copy.X86_64.kept s ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ trace.length = Target.x86_64.copySteps l.wire.size ∧
      (∀ a, ¬l.recordData.Contains a → t.mem.read a = s.mem.read a) ∧
      RecordAt (recordView l t.mem.read) l.wire := by
  have termination := checked.termination
  have reference := checked.reference
  have safety := checked.memorySafety
  have abi := checked.abi
  simp only [Copy.X86_64.requirements] at termination reference safety abi
  obtain ⟨t, trace, done, live, steps⟩ := (termination g s entry).1
  obtain ⟨kept, sp, _⟩ := abi g s t trace entry done
  have frame := (safety g s t trace entry done).2
  have data := (reference g s t trace entry done).1
  rw [Copy.reference, copy_bytes, copy_bytes, dst, src, count] at data
  rw [count] at steps
  rw [show destination s = l.recordData by rw [destination, dst, count]; rfl] at frame
  exact ⟨t, trace, done, kept, sp, live, steps, frame,
    record_after_copy v header event (fun a _ => frame a) data⟩

end Discv5.OnAddNode.X86_64
