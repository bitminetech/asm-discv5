import Proofs.Discv5ZeroRISCV64Concurrency
import Proofs.Discv5ZeroRISCV64Trace

namespace Discv5.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (Placement pointer link virtualMemory patchRAM)

private theorem canonical {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {s : Machine} (entry : Entry layout ordinary base s) :
    ∃ t, StatePath base (link s) s (publicTrace base (pointer s) (count s).toNat)
          (plan layout base (link s) (pointer s) (count s).toNat s) t ∧
      t.regs.get? .PC = some (link s) ∧ Kept s t ∧ RAMFrame ordinary s t ∧
      t.mem = (fill layout s (pointer s) (count s).toNat).mem ∧
      pointer t = returnPointer (pointer s) (count s).toNat ∧ count t = 0 := by
  have frame : LoadedFrame layout ordinary base s s := ⟨.refl s, .refl ordinary s, entry.loaded⟩
  have span : Span (output s) (pointer s) (count s).toNat := by
    intro i hi
    exact offset_in_region entry.outputValid hi
  have n : s.regs.get? .x11 = some (BitVec.ofNat 64 (count s).toNat) := by simpa using entry.len
  obtain ⟨t, path, kept, ram, mem, returned, zero, pointerEq⟩ :=
    fill_call entry frame (pointer s) (count s).toNat (count s).isLt entry.starts entry.ptr n span
  exact ⟨t, path, returned, kept, ram, mem,
    by simp [pointer, returnPointer, pointerEq], by simp [count, zero]⟩

private theorem actual {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {s t : Machine} {trace : List Access} (entry : Entry layout ordinary base s) (run : Completed base s t trace) :
    trace = publicTrace base (pointer s) (count s).toNat ∧
      StatePath base (link s) s trace (plan layout base (link s) (pointer s) (count s).toNat s) t ∧
      Kept s t ∧ RAMFrame ordinary s t ∧
      t.mem = (fill layout s (pointer s) (count s).toNat).mem ∧
      pointer t = returnPointer (pointer s) (count s).toNat ∧ count t = 0 := by
  obtain ⟨other, path, returned, facts⟩ := canonical entry
  obtain ⟨rfl, rfl⟩ := run.1.unique path.erase run.2 returned
  exact ⟨rfl, path, facts⟩

private theorem byteFrame {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {s t : Machine} {trace : List Access} (entry : Entry layout ordinary base s) (run : Completed base s t trace)
    (a : Nat) (outside : ¬Backing layout s a) : t.mem[a]? = s.mem[a]? := by
  rw [(actual entry run).2.2.2.2.1, fill_cell]
  exact if_neg outside

private theorem byteZero {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {s t : Machine} {trace : List Access} (entry : Entry layout ordinary base s) (run : Completed base s t trace)
    (a : Address) (within : (output s).Contains a) : virtualMemory layout t a = 0 := by
  obtain ⟨i, hi, eq⟩ := region_offset_exists entry.outputValid within
  change (t.mem[(layout.physical a).toNat]?).getD 0 = _
  rw [(actual entry run).2.2.2.2.1, fill_cell, if_pos ⟨i, hi, by rw [eq]; rfl⟩]
  rfl

private theorem sameTrace {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {a b af bf : Machine} {ta tb : List Access} (ea : Entry layout ordinary base a)
    (eb : Entry layout ordinary base b) (same : PublicEq a b)
    (ra : Completed base a af ta) (rb : Completed base b bf tb) : ta = tb := by
  rw [(actual ea ra).1, (actual eb rb).1, same.1, same.2.1]

private theorem patchedCall {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {s t : Machine} {trace : List Access} (entry : Entry layout ordinary base s) (run : Completed base s t trace)
    {peer : Address} (byte : BitVec 8) (outside : PeerAddress layout ordinary base s peer) :
    StatePath base (link s) (patchRAM s peer byte) trace
      ((plan layout base (link s) (pointer s) (count s).toNat s).map (fun m => patchRAM m peer byte))
      (patchRAM t peer byte) := by
  let p := pointer s
  let n := (count s).toNat
  have apart (i : Nat) (hi : i < n) : peer ≠ layout.physical (p + BitVec.ofNat 64 i) :=
    outside.2.2 _ (offset_in_region entry.outputValid hi)
  have plans := plan_patch layout base (link s) p peer n s byte apart
  obtain ⟨u, chosen, _, _⟩ := canonical (entry_patch entry byte outside)
  change StatePath base (link s) (patchRAM s peer byte) (publicTrace base p n)
    (plan layout base (link s) p n (patchRAM s peer byte)) u at chosen
  rw [plans] at chosen
  have finalEq : u = patchRAM t peer byte := by
    rw [← chosen.last, List.getLastD_map, (actual entry run).2.1.last]
  rw [finalEq, ← (actual entry run).1] at chosen
  exact chosen

theorem baseline : Discv5.Baseline.Equal requirements where
  reference := by
    intro layout ordinary base s t trace entry run
    refine ⟨(actual entry run).2.2.2.2.2.1, ?_⟩
    intro p inside
    unfold reference
    have contains : (pointer s).toNat ≤ p.toNat ∧ p.toNat < (pointer s).toNat + (count s).toNat := inside
    rw [if_pos contains]
    exact byteZero entry run p inside
  abi := fun _ _ _ _ _ _ entry run => ⟨(actual entry run).2.2.1, run.2⟩
  memorySafety := by
    intro layout ordinary base s t trace entry run
    have checked := actual entry run
    refine ⟨fun event seen => trace_granted entry (checked.1 ▸ seen), checked.2.2.2.1, byteFrame entry run⟩
  termination := by
    intro layout ordinary base s entry
    obtain ⟨t, path, ended, _⟩ := canonical entry
    refine ⟨t, _, ⟨path.erase, ended⟩, trace_length _ _ _, ?_⟩
    intro u other alternative
    exact alternative.1.unique path.erase alternative.2 ended
  concurrency := by
    intro layout ordinary base s t trace entry run peer byte outside
    have checked := actual entry run
    refine ⟨?_, ?_⟩
    · intro event seen
      have grant := trace_granted entry (checked.1 ▸ seen)
      exact ⟨fun g hg i hi => outside.2.1 _ (grant.2.1 g hg i hi).1,
        fun a wrote => outside.2.2 _ (grant.2.2 a wrote).1⟩
    · intro middle head tail before after
      have traceEq := ((before.append after).unique run.1 run.2 run.2).2
      have original := checked.2.1
      have patched := patchedCall entry run byte outside
      rw [← traceEq] at original patched
      exact original.patch_suffix before patched
  publicTrace := fun _ _ _ _ _ _ _ _ _ ea eb same ra rb => sameTrace ea eb same ra rb
  disclosure := by
    intro layout ordinary base a b af bf ta tb ea eb same ra rb
    have afacts := (actual ea ra).2.2.2.2.2
    have bfacts := (actual eb rb).2.2.2.2.2
    have outEq : output a = output b := by simp [output, same.1, same.2.1]
    refine ⟨by rw [afacts.1, bfacts.1, same.1, same.2.1], afacts.2.trans bfacts.2.symm, ?_⟩
    intro p inA
    exact (byteZero ea ra p inA).trans (byteZero eb rb p (outEq ▸ inA)).symm
  timing := by
    intro cost layout ordinary base a b af bf ta tb ea eb same ra rb
    rw [sameTrace ea eb same ra rb]
  effects := by
    intro layout ordinary base s t trace entry run
    refine ⟨(actual entry run).2.2.1, fun a codeMember => ?_⟩
    have outside : ¬Backing layout s (layout.physical a).toNat := by
      rintro ⟨i, hi, alias⟩
      exact entry.env.disjoint _ _ codeMember (offset_in_region entry.outputValid hi) (BitVec.eq_of_toNat_eq alias)
    exact congrArg (fun raw : Option (BitVec 8) => raw.getD 0) (byteFrame entry run _ outside)

end Discv5.Zero.RISCV64

theorem RISCV64.discv5_zero.equal : Discv5.Baseline.Equal Discv5.Zero.RISCV64.requirements :=
  Discv5.Zero.RISCV64.baseline
