import ImportedProofs.Discv5ENRDecode.RISCV64.Layout
import ImportedProofs.Discv5ReseedRISCV64.Finish

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset read8_of_cell entry_read64_cells)

variable {linked : LinkedImage} {s u : CPU} {input : ByteList} {size : Nat}

theorem zero_outside (call : AtZero linked s u) {a : Addr} (apart : ¬(outputBuffer s).Contains a) :
    (cleared u).mem.cells a = (saveMemory s).cells a := by
  have away : ¬(zeroRegion u).Contains a := by rw [call.area]; exact apart
  exact (clear_outside _ away).trans (congrArg (fun m : Memory => m.cells a) call.memory)

theorem zero_resident (call : AtZero linked s u)
    (apart : (imageRegion linked).Disjoint (outputBuffer s)) : Resident linked (cleared u) := by
  refine ⟨?_, (sameExec (clear_permissions u) _ _).trans call.image.executable⟩
  intro i fit
  rw [image_extent] at fit
  have grant : (imageRegion linked).Valid := by unfold Region.Valid; cases linked <;> decide +kernel
  have live := caller_region_contains_offset _ grant i fit
  have outside : ¬(zeroRegion u).Contains (linkedAddress linked + BitVec.ofNat 64 i) := by
    rw [call.area]
    exact fun hit => apart _ ⟨live, hit⟩
  exact (read8_of_cell _ (clear_outside _ outside)).trans (call.image.loaded i (by rw [image_extent]; exact fit))

theorem zero_frame (call : AtZero linked s u) (b : Buffers s input size) :
    ExitFrame s (cleared u) := by
  have slotSafe (i : Nat) (hi : i < 13) (j : Nat) (hj : j < 8) :
      (cleared u).mem.cells (frameBase s + slot i + BitVec.ofNat 64 j) =
        (saveMemory s).cells (frameBase s + slot i + BitVec.ofNat 64 j) := by
    apply zero_outside call
    intro hit
    apply b.outputStack _ ⟨hit, b.saved_stack _ ?_⟩
    rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add, ← saved_base]
    exact caller_region_contains_offset _ b.saved_valid _ (by change 8 * i + j < 104; omega)
  refine ⟨(cleared_reg u 2 (by decide) (by decide)).trans call.sp, ?_, ?_⟩
  · intro i hi
    exact (entry_read64_cells _ _ _ (slotSafe i hi)).trans (saved_intact s i hi)
  · intro i hi
    have r := caller_region_read _ _ b.saved_valid
      (fun a hit => b.stack.reads a (b.saved_stack _ hit)) (8 * i) 8 (by change 8 * i + 8 ≤ 104; omega)
    rw [saved_base] at r
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    rw [canRead_same_cells _ _ _ _ (slotSafe i hi)]
    exact ⟨b.slot_aligned i, Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r⟩

theorem zero_input (call : AtZero linked s u) (b : Buffers s input size)
    {a : Addr} (inside : (inputBuffer s input).Contains a) :
    (cleared u).mem.cells a = s.mem.cells a :=
  (zero_outside call (fun hit => b.inputOutput _ ⟨inside, hit⟩)).trans
    (b.saved_outside (fun hit => b.inputStack _ ⟨inside, hit⟩))

theorem zero_scratch (call : AtZero linked s u) (b : Buffers s input size)
    {a : Addr} (inside : (scratchBuffer s size).Contains a) :
    (cleared u).mem.cells a = s.mem.cells a :=
  (zero_outside call (fun hit => b.scratchOutput _ ⟨inside, hit⟩)).trans
    (b.saved_outside (fun hit => b.scratchStack _ ⟨inside, hit⟩))

end Discv5.ENRDecode.RISCV64
