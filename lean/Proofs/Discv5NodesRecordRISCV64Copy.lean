import Proofs.Discv5NodesRecordPayload
import Requirements.Discv5CopyRISCV64

namespace Discv5.NodesRecord.RISCV64

open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open LeanRV64D Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion CodeLoaded input output
  pointer sourcePointer count link)

/-- Restrict the parent's RAM mapping and ordinary-byte permissions,
including physical alias exclusions, to the two copy spans. -/
theorem restrict_ram {l : Layout} {d : Descriptor l} {p : Placement} {s : Machine} {base : Address}
    (v : l.Valid) (small : d.wire.size ≤ 300)
    (ram : LinuxBoundary p s (codeRegion base) l.message l.record) :
    LinuxBoundary p s (codeRegion base) d.inputSpan d.recordData := by
  have src := (d.input_payload v).2
  have dst := (d.record_payload v small).2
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

theorem copy_entry {l : Layout} {d : Descriptor l} {p : Placement} {s : Machine} {base ret : Address}
    (v : l.Valid) (target : l.target = .riscv64) (small : d.wire.size ≤ 300)
    (pc : s.regs.get? .PC = some base) (dst : s.regs.get? .x10 = some d.recordData.base)
    (src : s.regs.get? .x11 = some d.inputSpan.base)
    (len : s.regs.get? .x12 = some (BitVec.ofNat 64 d.wire.size))
    (sp : s.regs.get? .x2 = some l.childSP) (ra : s.regs.get? .x1 = some ret)
    (image : CodeLoaded p base s) (fit : (codeRegion base).Valid)
    (text : (codeRegion base).Disjoint l.workspace) (aligned : base.toNat % 4 = 0)
    (outside : ¬ (codeRegion base).Contains ret) (returnAligned : Sail.BitVec.access ret 0 = 0#1)
    (returnExec : p.executable ret)
    (ram : LinuxBoundary p s (codeRegion base) l.message l.record) : Copy.RISCV64.Entry p base s := by
  have bound := d.record_data_inside v small
  have n : (count s).toNat = d.wire.size := by simp [count, len, d.source_count v]
  have dstEq : output s = d.recordData := by rw [output, n, pointer, dst]; rfl
  have i : input s = d.inputSpan := by rw [input, n, sourcePointer, src]; rfl
  have r : link s = ret := by simp [link, ra]
  refine ⟨image, pc, ?_, ?_, ?_, ?_, fit, ?_, ?_, ?_, ?_, aligned, ⟨l.childSP, sp, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [pointer, dst]; rfl
  · rw [sourcePointer, src]; rfl
  · rw [count, len]; rfl
  · rw [r]; exact ra
  · rw [i]; exact (d.input_payload v).1
  · rw [i,dstEq]; exact d.copy_separate v small
  · rw [dstEq]; exact bound.1
  · rw [dstEq]; exact fun a codeAt hit => text a codeAt (bound.2 a hit)
  · rw [Layout.child_alignment v, target]; rfl
  · rw [r]; exact returnAligned
  · rw [r]; exact returnExec
  · rw [r]; exact outside
  · rw [i,dstEq]; exact restrict_ram (d := d) v small ram

open Discv5.Copy.RISCV64 (virtualMemory inputBytes outputBacking)

private theorem copy_bytes (p : Placement) (s : Machine) (a : Address) (n : Nat) :
    inputBytes p s n a = observeBytes (virtualMemory p s) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [inputBytes, observe_succ, ih]

theorem copied (checked : Equal Copy.RISCV64.requirements) {l : Layout} {d : Descriptor l} {p : Placement}
    {base : Address} {s : Machine} (v : l.Valid) (small : d.wire.size ≤ 300)
    (header : Header l (virtualMemory p s) d.lengthWord) (event : WireBytes d (virtualMemory p s))
    (dst : pointer s = d.recordData.base) (src : sourcePointer s = d.inputSpan.base)
    (len : (count s).toNat = d.wire.size) (entry : Copy.RISCV64.Entry p base s)
    (ram : LinuxBoundary p s (codeRegion base) l.message l.record) :
    ∃ t trace, Copy.RISCV64.Call base s t trace ∧ Copy.RISCV64.Kept s t ∧
      trace.length = Target.riscv64.copySteps d.wire.size ∧
      (∀ a, ¬outputBacking p s a → t.mem[a]? = s.mem[a]?) ∧
      RecordAt (recordView l (virtualMemory p t)) d.wire := by
  have termination := checked.termination
  have reference := checked.reference
  have safety := checked.memorySafety
  have abi := checked.abi
  simp only [Copy.RISCV64.requirements] at termination reference safety abi
  obtain ⟨t, trace, done, steps⟩ := (termination p base s entry).1
  have kept := (abi p base s t trace entry done).1
  have frame := (safety p base s t trace entry done).2.2.2.1
  have data := (reference p base s t trace entry done).1
  have extent : (output s).size = d.wire.size := len
  rw [Copy.reference, Copy.RISCV64.disclosed, copy_bytes, copy_bytes, dst, src, extent,
    show (input s).size = d.wire.size from len] at data
  rw [extent] at steps
  refine ⟨t, trace, done, kept, steps, frame, record_after_copy v header event ?_ data⟩
  intro a inside outside
  have apart : ¬outputBacking p s (p.physical a).toNat := by
    rintro ⟨i, hi, eq⟩
    rw [dst] at eq
    have valid := d.record_payload v small
    have short : i < d.recordData.size := by rw [extent] at hi; exact hi
    have hit : d.recordData.Contains (d.recordData.base + BitVec.ofNat 64 i) := by
      rw [Region.Contains, window_base valid.1 short]
      omega
    have same := ram.distinct _ _ inside (valid.2 _ hit) (BitVec.eq_of_toNat_eq eq)
    exact outside (same.symm ▸ hit)
  exact congrArg (fun opt : Option (BitVec 8) => opt.getD 0) (frame _ apart)

end Discv5.NodesRecord.RISCV64
