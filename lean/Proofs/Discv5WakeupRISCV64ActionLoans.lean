import Proofs.Discv5WakeupRISCV64ActionFrame

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem ready_protected_byte {p : Placement} {s before : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s)
    (memory : before.mem = (preparedState p base s values).mem)
    {address : Address} (inside : ProtectedByte p s address) :
    (view p before).byteAt address = (view p s).byteAt address := by
  have prepared : (preparedState p base s values).mem = (prologueState p base s values).mem := advance_mem _ _ _ _ _ _
  rw [same_view memory, same_view prepared]
  exact prologue_protected_byte entry values inside

theorem ready_protected_word {p : Placement} {s before : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s)
    (memory : before.mem = (preparedState p base s values).mem) {address : Address}
    (inside : ∀ i < 8, ProtectedByte p s (address + BitVec.ofNat 64 i)) :
    readWord p before address = readWord p s address := by
  unfold readWord Discv5.Action.RISCV64.readWord
  apply mappedBytes_equal
  intro i hi
  exact ready_protected_byte entry values memory (inside i hi)

theorem action_buffer_unchanged {p : Placement} {s before : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s)
    (memory : before.mem = (preparedState p base s values).mem)
    (context : (scratch s).toNat + 24 ≤ 2^64)
    (scratchReg : Gpr.read before .a0 = some (scratch s))
    (header : Span (outputLoan p s) (Discv5.Action.RISCV64.buffer p s) 8) :
    Discv5.Action.RISCV64.bufferLoan p before = outputLoan p s := by
  have arg : Discv5.Action.RISCV64.argScratch before = scratch s := by
    unfold Discv5.Action.RISCV64.argScratch
    change before.regs.get? .x10 = _ at scratchReg
    rw [scratchReg]
    rfl
  have scratchField : Discv5.Action.RISCV64.scratchField before = Discv5.Action.RISCV64.scratchField s := by
    simp [Discv5.Action.RISCV64.scratchField, arg, scratch]
  have scratchSpan : Span (Discv5.Action.RISCV64.scratchLoan s) (Discv5.Action.RISCV64.scratchField s) 8 := by
    have fieldValid : (Discv5.Action.RISCV64.scratchLoan s).Valid := by
      change (Discv5.Action.RISCV64.scratchField s).toNat + 8 ≤ 2^64
      change (scratch s + 16#64).toNat + 8 ≤ 2^64
      rw [BitVec.toNat_add]
      change ((scratch s).toNat + 16) % 2^64 + 8 ≤ 2^64
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simpa [Discv5.Action.RISCV64.scratchLoan] using
      Discv5.Action.RISCV64.region_span fieldValid (off := 0) (n := 8) (by change 0 + 8 ≤ 8; decide)
  have fieldWord := ready_protected_word entry values memory (address := Discv5.Action.RISCV64.scratchField s)
    (fun i hi => .inr (.inr (.inl (scratchSpan i hi))))
  have buffer : Discv5.Action.RISCV64.buffer p before = Discv5.Action.RISCV64.buffer p s := by
    unfold Discv5.Action.RISCV64.buffer
    rw [scratchField]
    exact fieldWord
  have capWord := ready_protected_word entry values memory (address := Discv5.Action.RISCV64.buffer p s)
    (fun i hi => .inr (.inr (.inr (header i hi))))
  have capacity : Discv5.Action.RISCV64.capacity p before = Discv5.Action.RISCV64.capacity p s := by
    unfold Discv5.Action.RISCV64.capacity
    rw [buffer]
    exact congrArg BitVec.toNat capWord
  simp [Discv5.Action.RISCV64.bufferLoan, outputLoan, buffer, capacity]

end Discv5.Wakeup.RISCV64
