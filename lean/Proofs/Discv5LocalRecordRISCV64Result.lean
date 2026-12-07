import Requirements.Discv5LocalRecordRISCV64
import Proofs.Discv5LocalRecordRISCV64Return
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement patchWord patch_word_outside restored_keep)
open Discv5.Copy.RISCV64 (inputBytes inputBytes_length)

set_option Elab.async false
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

theorem spill_outside {p : Placement} {s : Machine} {base physical : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13) (away : ¬stackPhysical p s physical) :
    (spillMemory p s n).mem[physical.toNat]? = s.mem[physical.toNat]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    unfold Discv5.Bucket.RISCV64.spillMemory
    rw [patch_word_outside, ih (by omega)]
    intro j byte same
    have back := entry.platform.contiguous _ (fun i hi => .inl (span i hi)) aligned j byte
    exact away ⟨_, span j byte, back.trans same.symm⟩

theorem returned_status (s t : Machine) (base : Address) :
    (returned s t base).regs.get? .x10 = t.regs.get? .x10 := by
  unfold returned released prepared
  simp (config := {decide := true}) only [read_put_other]
  exact restored_keep s t (restoreBase base) 13 .x10 (.inr rfl)

theorem short_status {p : Placement} {s : Machine} {base : Address} (short : ¬Fits p s) :
    (shortReturn p s base).regs.get? .x10 = some 1 := by
  have fails : decide (¬Fits p s) = true := decide_eq_true short
  by_cases small : bufferSize p s < headerSize
  · have smallTrue : decide (bufferSize p s < headerSize) = true := decide_eq_true small
    simp (config := {decide := true}) only [shortReturn, if_pos small, checkedHeader, smallTrue, branchAdvance,
      branchPrepared, if_true, headerReg, sizeLoaded, lengthLoaded, failureCode, writeAdvance, prepared,
      Gpr.write, read_put_other, read_put]
  · have smallFalse : decide (bufferSize p s < headerSize) = false := decide_eq_false small
    simp (config := {decide := true}) only [shortReturn, if_neg small, checkedLength, fails, checkedHeader,
      smallFalse, Bool.false_eq_true, if_false, branchAdvance, branchPrepared, if_true, availableReg, headerReg,
      sizeLoaded, lengthLoaded, failureCode, writeAdvance, prepared, Gpr.write, read_put_other, read_put]

def successStatus (base : Address) (u : Machine) : Machine :=
  writeAdvance base 30 u .x10 0 (sitePC base 31)

theorem success_status {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (post : CopyReturned p s (copyStart p s base) t base) :
    BodyReplay base (link s) t [event base 30] (successStatus base t) ∧
      ReturnReady p s (successStatus base t) base := by
  obtain ⟨ran, frame⟩ := write_at (i := 30) (j := 31) entry post.frame post.pc .x10 0 0
    (Discv5.Bucket.RISCV64.add_immediate 0 _ _ 0 (Gpr.run_read _ .zero 0 rfl) (Gpr.run_write _ .x10 0)) rfl rfl
  refine ⟨ran, ⟨read_put _ _ _, ?_, frame, post.stack⟩⟩
  simpa (config := {decide := true}) only [successStatus, writeAdvance, prepared, Gpr.write, read_put_other] using post.sp

private theorem patch_same_at {s t : Machine} {start data physical : Address}
    (old : s.mem[physical.toNat]? = t.mem[physical.toNat]?) :
    (patchWord s start data).mem[physical.toNat]? = (patchWord t start data).mem[physical.toNat]? := by
  by_cases inside : ∃ i < 8, physical = start + BitVec.ofNat 64 i
  · obtain ⟨i, hi, rfl⟩ := inside
    rw [Discv5.Action.RISCV64.patch_word_byte _ _ _ _ hi, Discv5.Action.RISCV64.patch_word_byte _ _ _ _ hi]
  · have away (i : Nat) (hi : i < 8) : physical ≠ start + BitVec.ofNat 64 i :=
      fun eq => inside ⟨i, hi, eq⟩
    rw [patch_word_outside away, patch_word_outside away]
    exact old

theorem header_exact {p : Placement} {s : Machine} {base physical : Address}
    (entry : Entry p s base) (cursor : Cursor p s base 23 (checkedLength p s base))
    (away : ¬stackPhysical p s physical) :
    (copyStart p s base).mem[physical.toNat]? = (publishedHeader p s).mem[physical.toNat]? := by
  have memory := cursor.memory
  have initial : (offsetValue p s base).mem[physical.toNat]? = s.mem[physical.toNat]? := by
    change (checkedLength p s base).mem[physical.toNat]? = _
    rw [memory]
    exact spill_outside entry 13 (by decide) away
  exact patch_same_at (patch_same_at initial)

private theorem expected_bytes (p : Placement) (s : Machine) :
    copyRecord (bufferSize p s) (sourceBytes p s) = if Fits p s then some (sourceBytes p s) else none := by
  unfold copyRecord sourceBytes
  rw [inputBytes_length]

theorem short_result {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (short : ¬Fits p s) (cursor : Cursor p s base 31 (shortReturn p s base)) :
    Result p s (returned s (shortReturn p s base) base) := by
  have expected : ResultFor p s (returned s (shortReturn p s base) base) (copyRecord (bufferSize p s) (sourceBytes p s)) := by
    rw [expected_bytes, if_neg short]
    refine ⟨(returned_status _ _ _).trans (short_status short), ?_⟩
    intro physical away
    rw [returned_mem, cursor.memory]
    exact spill_outside entry 13 (by decide) away
  exact ⟨expected, fun _ encoded => source_eq_ethlib encoded ▸ expected⟩

theorem copied_result {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) (cursor : Cursor p s base 23 (checkedLength p s base))
    (post : CopyReturned p s (copyStart p s base) t base) :
    Result p s (returned s (successStatus base t) base) := by
  have expected : ResultFor p s (returned s (successStatus base t) base) (copyRecord (bufferSize p s) (sourceBytes p s)) := by
    rw [expected_bytes, if_pos fits]
    refine ⟨(returned_status _ _ _).trans ?_, ?_, ?_⟩
    · simp (config := {decide := true}) only [successStatus, writeAdvance, Gpr.write, read_put_other, read_put]
    · have mem : (returned s (successStatus base t) base).mem = t.mem := returned_mem _ _ _
      have get (a : Address) : Discv5.Copy.RISCV64.virtualMemory (copyPlacement p) (returned s (successStatus base t) base) a =
          Discv5.Copy.RISCV64.virtualMemory (copyPlacement p) t a := by
        unfold Discv5.Copy.RISCV64.virtualMemory
        rw [mem]
      have bytes (n : Nat) (a : Address) : inputBytes (copyPlacement p) (returned s (successStatus base t) base) n a =
          inputBytes (copyPlacement p) t n a := by
        induction n generalizing a with
        | zero => rfl
        | succ n ih => simp only [inputBytes, get, ih]
      exact (bytes _ _).trans post.bytes
    · intro physical noStack noPayload
      rw [returned_mem]
      exact (post.outsidePayload physical noPayload).trans (header_exact entry cursor noStack)
  exact ⟨expected, fun _ encoded => source_eq_ethlib encoded ▸ expected⟩

end Discv5.LocalRecord.RISCV64
