import Proofs.Discv5WakeupRISCV64Trace

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem offsets_equal {p : Address} {i j : Nat} (first : i < 2^64) (second : j < 2^64)
    (same : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j) : i = j := by
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt second] using eq

/-- The deadline store cannot alter the Action count or its two-word header. -/
theorem payload_preserves_header {p : Placement} {actual : Nat} {before after final : Machine} {base : Address}
    (callee : Discv5.Action.RISCV64.Entry p actual before base)
    (space : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before)
    (size : Discv5.Action.RISCV64.size before = 24)
    (memory : final.mem = (patchWord after (p.physical (Discv5.Action.RISCV64.output p before + 16#64))
      value).mem) :
    readWord p final (Discv5.Action.RISCV64.countField p before) = readWord p after (Discv5.Action.RISCV64.countField p before) ∧
    ∀ i < 16, (view p final).byteAt (Discv5.Action.RISCV64.output p before + BitVec.ofNat 64 i) =
      (view p after).byteAt (Discv5.Action.RISCV64.output p before + BitVec.ofNat 64 i) := by
  let output := Discv5.Action.RISCV64.output p before
  let count := Discv5.Action.RISCV64.countField p before
  have allOutput := Discv5.Action.RISCV64.output_span callee space
  have allCount := Discv5.Action.RISCV64.count_span callee
  have patchSpan : Span (Discv5.Action.RISCV64.bufferLoan p before) (output + 16#64) 8 := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact allOutput (16 + i) (by rw [size]; omega)
  have patchAligned : (output + 16#64).toNat % 8 = 0 := by
    have valid := Discv5.Action.RISCV64.output_valid callee space
    change output.toNat + Discv5.Action.RISCV64.size before ≤ 2^64 at valid
    rw [size] at valid
    exact Discv5.Action.RISCV64.aligned_offset (off := 16) (by omega)
      (Discv5.Action.RISCV64.output_align callee space) (by decide)
  have headerApart (i j : Nat) (hi : i < 16) (hj : j < 8) :
      p.physical (output + BitVec.ofNat 64 i) ≠ p.physical (output + 16#64 + BitVec.ofNat 64 j) := by
    intro alias
    have ownHeader := allOutput i (by rw [size]; omega)
    have ownPatch := patchSpan j hj
    have eq := callee.platform.writeDistinct _ _ (.inr ownHeader) (.inr ownPatch) alias
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    have offsets := offsets_equal (p := output) (i := i) (j := 16 + j) (by omega) (by omega) eq
    omega
  have countApart (i j : Nat) (hi : i < 8) (hj : j < 8) :
      p.physical (count + BitVec.ofNat 64 i) ≠ p.physical (output + 16#64 + BitVec.ofNat 64 j) := by
    intro alias
    have eq := callee.platform.writeDistinct _ _ (.inr (allCount i hi)) (.inr (patchSpan j hj)) alias
    have fit := Discv5.Action.RISCV64.allocation_fits callee space
    have limit : Discv5.Action.RISCV64.capacity p before < 2^64 :=
      (Discv5.Action.RISCV64.readWord p before (Discv5.Action.RISCV64.buffer p before)).isLt
    change Discv5.Action.RISCV64.buffer p before + BitVec.ofNat 64 16 + BitVec.ofNat 64 i =
      Discv5.Action.RISCV64.buffer p before + BitVec.ofNat 64 (Discv5.Action.bufferHeader + Discv5.Action.RISCV64.used p before) +
        16#64 + BitVec.ofNat 64 j at eq
    repeat rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    have offsets := offsets_equal (by omega) (by omega) eq
    unfold Discv5.Action.bufferHeader at offsets
    omega
  have stable (addr : Address) (apart : ∀ j < 8, p.physical addr ≠ p.physical (output + 16#64 + BitVec.ofNat 64 j)) :
      (view p final).byteAt addr = (view p after).byteAt addr := by
    change (final.mem[(p.physical addr).toNat]?).getD 0 = _
    rw [memory]
    have away : ∀ j < 8, p.physical addr ≠ p.physical (output + 16#64) + BitVec.ofNat 64 j := by
      intro j hj
      rw [← callee.platform.contiguous (output + 16#64) (fun k hk => .inr (patchSpan k hk)) patchAligned j hj]
      exact apart j hj
    rw [patch_word_outside away]
    rfl
  constructor
  · unfold readWord Discv5.Action.RISCV64.readWord
    apply mappedBytes_equal
    intro i hi
    exact stable _ (fun j hj => countApart i j hi hj)
  · intro i hi
    exact stable _ (fun j hj => headerApart i j hi hj)

/-- Once Action succeeds, the wrapper preserves its published count and header
while replacing only the payload word. -/
theorem published_header {p : Placement} {actual : Nat} {before after final : Machine} {base : Address}
    (callee : Discv5.Action.RISCV64.Entry p actual before base)
    (space : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before)
    (size : Discv5.Action.RISCV64.size before = 24)
    (result : Discv5.Action.RISCV64.Result p before after)
    (memory : final.mem = (patchWord after (p.physical (Discv5.Action.RISCV64.output p before + 16#64)) value).mem) :
    let record := Discv5.Action.Reservation.mk (Discv5.Action.bufferHeader + Discv5.Action.RISCV64.used p before)
      24 (Discv5.Action.RISCV64.used p before + 24) (Discv5.Action.RISCV64.argKind before)
    readWord p final (Discv5.Action.RISCV64.countField p before) = BitVec.ofNat 64 record.usedAfter ∧
      ∀ i < 16, (view p final).byteAt (Discv5.Action.RISCV64.output p before + BitVec.ofNat 64 i) = record.byte i := by
  have preserve := payload_preserves_header callee space size memory
  have reservation := Discv5.Action.reference_fits (capacity := Discv5.Action.RISCV64.capacity p before)
    (used := Discv5.Action.RISCV64.used p before) (length := Discv5.Action.RISCV64.size before)
    (kind := Discv5.Action.RISCV64.argKind before) space
  unfold Discv5.Action.RISCV64.Result at result
  rw [reservation, size] at result
  refine ⟨preserve.1.trans result.2.1, ?_⟩
  intro i hi
  exact (preserve.2 i hi).trans (result.2.2.1 i (by change i < 24; omega))

end Discv5.Wakeup.RISCV64
