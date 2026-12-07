import Proofs.Discv5LocalRecordRISCV64Copy

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patch_word_outside)

set_option maxRecDepth 4096

def stackCells (p : Placement) (s t : Machine) : Prop :=
  ∀ a, (stack s).Contains a → t.mem[(p.physical a).toNat]? = (spillMemory p s 13).mem[(p.physical a).toNat]?

theorem stack_buffer_disjoint {p : Placement} {s : Machine} {base a b : Address}
    (entry : Entry p s base) (stk : (stack s).Contains a)
    (buf : (bufferLoan p s).Contains b) : p.physical a ≠ p.physical b := by
  intro eq
  have same := entry.platform.writeDistinct a b (.inl stk) (.inr buf) eq
  exact (entry.stackApart a stk).2.2 (same ▸ buf)

theorem store_off_stack {p : Placement} {s u : Machine} {base a addr value : Address}
    (entry : Entry p s base) (owns : (stack s).Contains a)
    (span : Span (bufferLoan p s) addr 8) (aligned : addr.toNat % 8 = 0) :
    (Discv5.Bucket.RISCV64.patchWord u (p.physical addr) value).mem[(p.physical a).toNat]? =
      u.mem[(p.physical a).toNat]? := by
  have contiguous := entry.platform.contiguous addr (fun i hi => .inr (span i hi)) aligned
  exact patch_word_outside (fun i hi => by rw [← contiguous i hi]; exact stack_buffer_disjoint entry owns (span i hi))

theorem copy_start_stack_cells {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) (cursor : Cursor p s base 23 (checkedLength p s base)) :
    stackCells p s (copyStart p s base) := by
  intro a owns
  have first := store_off_stack (u := prepared base 24 (offsetValue p s base)) (value := 24)
    entry owns (offset_span entry fits) (output_alignment entry 8 (by decide) (by decide))
  have second := store_off_stack (u := prepared base 25 (offsetStored p s base)) (value := lengthWord p s)
    entry owns (count_span entry fits) (output_alignment entry 16 (by decide) (by decide))
  have initial : (prepared base 24 (offsetValue p s base)).mem = (spillMemory p s 13).mem := cursor.memory
  exact second.trans (first.trans (congrArg (fun cells => cells[(p.physical a).toNat]?) initial))

abbrev CheckedCopy := Equal Discv5.Copy.RISCV64.requirements

structure CopyReturned (p : Placement) (s u v : Machine) (base : Address) : Prop where
  pc : v.regs.get? .PC = some (copyResume base)
  sp : v.regs.get? .x2 = some (stack s).base
  frame : Frame p s v
  stack : stackCells p s v
  outsidePayload : ∀ a, ¬ (∃ v, (payload p s).Contains v ∧ p.physical v = a) →
    v.mem[a.toNat]? = u.mem[a.toNat]?
  bytes : Discv5.Copy.RISCV64.inputBytes (copyPlacement p) v (originSize p s) (payload p s).base =
    sourceBytes p s

theorem copy_returned {p : Placement} {s u : Machine} {base : Address}
    (copy : CheckedCopy) (entry : Entry p s base) (fits : Fits p s)
    (startCursor : Cursor p s base 23 (checkedLength p s base))
    {trace : List Discv5.Copy.RISCV64.Access}
    (done : Discv5.Copy.RISCV64.Call (copyPC base) (copyStart p s base) u trace) :
    CopyReturned p s (copyStart p s base) u base := by
  let start := copyStart p s base
  have ready := (copy_arguments entry fits startCursor (output_header entry fits startCursor).2).2
  have child := copy_entry entry fits ready
  obtain ⟨output, input, resume⟩ := copy_region_arguments ready
  obtain ⟨kept, sp, pc⟩ := copy.abi (copyPlacement p) (copyPC base) start u trace child done
  have safe := copy.memorySafety (copyPlacement p) (copyPC base) start u trace child done
  have correct := copy.reference (copyPlacement p) (copyPC base) start u trace child done
  have outsidePayload (a : Address) (off : ¬(∃ v, (payload p s).Contains v ∧ p.physical v = a)) :
      u.mem[a.toNat]? = start.mem[a.toNat]? := by
    apply safe.2.2.2.1
    rintro ⟨i, hi, phys⟩
    have initial : Discv5.Copy.RISCV64.pointer start = (payload p s).base := congrArg Region.base output
    change i < (Discv5.Copy.RISCV64.output start).size at hi
    change a.toNat = (p.physical (Discv5.Copy.RISCV64.pointer start + BitVec.ofNat 64 i)).toNat at phys
    rw [output] at hi
    rw [initial] at phys
    have span := Discv5.Action.RISCV64.region_span (payload_valid entry fits) (off := 0) (n := originSize p s) (by simp [payload])
    have within : (payload p s).Contains ((payload p s).base + BitVec.ofNat 64 i) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span i hi
    exact off ⟨_, within, BitVec.eq_of_toNat_eq phys.symm⟩
  have startStack := copy_start_stack_cells entry fits startCursor
  have rootFrame : Frame p s u := by
    refine ⟨⟨ready.frame.stable.1.trans (copy_kept kept), ready.frame.stable.2.trans safe.2.2.2.2⟩, ?_⟩
    intro a off
    have excludes : ¬(∃ v, (payload p s).Contains v ∧ p.physical v = a) := fun ⟨v, own, eq⟩ =>
      off ⟨v, .inr (payload_subset entry fits own), eq.symm⟩
    exact (outsidePayload a excludes).trans (ready.frame.outside a off)
  have restoredStack : stackCells p s u := by
    intro a owned
    have excludes : ¬(∃ v, (payload p s).Contains v ∧ p.physical v = p.physical a) := fun ⟨v, own, eq⟩ =>
      stack_buffer_disjoint entry owned (payload_subset entry fits own) eq.symm
    exact (outsidePayload (p.physical a) excludes).trans (startStack a owned)
  refine ⟨pc.trans (congrArg some resume), sp.trans ready.sp, rootFrame, restoredStack, outsidePayload, ?_⟩
  have bytes := correct.1
  unfold Discv5.Copy.RISCV64.disclosed Discv5.Copy.reference at bytes
  change Discv5.Copy.RISCV64.inputBytes (copyPlacement p) u (Discv5.Copy.RISCV64.output start).size
    (Discv5.Copy.RISCV64.output start).base = Discv5.Copy.RISCV64.inputBytes (copyPlacement p) start
      (Discv5.Copy.RISCV64.input start).size (Discv5.Copy.RISCV64.input start).base at bytes
  rw [output, input] at bytes
  refine bytes.trans ?_
  unfold sourceBytes
  change Discv5.Copy.RISCV64.inputBytes (copyPlacement p) start (originSize p s) (bytesField s) = _
  have agree (n : Nat) (a : Address) (span : Span (origin p s) a n) :
      Discv5.Copy.RISCV64.inputBytes (copyPlacement p) start n a =
        Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n a := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      have first : (origin p s).Contains a := by simpa using span 0 (by omega)
      have next : Span (origin p s) (a + 1#64) n := by
        intro i hi
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add]
        exact span (1 + i) (by omega)
      have equal : Discv5.Copy.RISCV64.virtualMemory (copyPlacement p) start a =
          Discv5.Copy.RISCV64.virtualMemory (copyPlacement p) s a :=
        read_unchanged entry ready.frame (.inr (.inr (.inr first)))
      simp only [Discv5.Copy.RISCV64.inputBytes, equal, ih _ next]
  apply agree
  simpa only [origin, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
    bounded_span (off := 0) entry.originValid (by simp [origin] : 0 + originSize p s ≤ (origin p s).size)

theorem copy_run {p : Placement} {s : Machine} {base : Address}
    (copy : CheckedCopy) (entry : Entry p s base) (fits : Fits p s)
    (cursor : Cursor p s base 23 (checkedLength p s base)) :
    ∃ u trace, Discv5.Copy.RISCV64.Call (copyPC base) (copyStart p s base) u trace ∧
      trace.length = 7 * originSize p s + 2 ∧ CopyReturned p s (copyStart p s base) u base := by
  have ready := (copy_arguments entry fits cursor (output_header entry fits cursor).2).2
  have child := copy_entry entry fits ready
  obtain ⟨u, trace, done, len⟩ := (copy.termination (copyPlacement p) (copyPC base) (copyStart p s base) child).1
  rw [(copy_region_arguments ready).1] at len
  exact ⟨u, trace, done, len, copy_returned copy entry fits cursor done⟩

end Discv5.LocalRecord.RISCV64
