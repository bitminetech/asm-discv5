import Proofs.Discv5WakeupRISCV64Callee

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement stack stackPointer)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

structure CallInputs (p : Placement) (initial before : Machine) (base : Address) : Prop where
  sp : stackPointer before = (stack initial).base
  link : link before = resume base
  scratchField : Discv5.Action.RISCV64.scratchField before = Discv5.Action.RISCV64.scratchField initial
  buffer : Discv5.Action.RISCV64.buffer p before = Discv5.Action.RISCV64.buffer p initial
  capacity : Discv5.Action.RISCV64.capacity p before = Discv5.Action.RISCV64.capacity p initial
  used : Discv5.Action.RISCV64.used p before = Discv5.Action.RISCV64.used p initial
  size : Discv5.Action.RISCV64.size before = 24

theorem call_inputs {p : Placement} {actual : Nat} {initial before : Machine} {base : Address}
    (entry : FrameEntry p initial base) (data : CallEntryData p actual initial base)
    (values : SavedValues initial)
    (sp : Gpr.read before .sp = some (stack initial).base)
    (arg : Gpr.read before .a0 = some (scratch initial))
    (size : Gpr.read before .a2 = some 24#64)
    (ra : before.regs.get? .x1 = some (resume base))
    (memory : before.mem = (preparedState p base initial values).mem) : CallInputs p initial before base := by
  have loan := action_buffer_unchanged entry values memory data.contextValid arg data.header
  have buffer : Discv5.Action.RISCV64.buffer p before = Discv5.Action.RISCV64.buffer p initial := congrArg Region.base loan
  have capacity : Discv5.Action.RISCV64.capacity p before = Discv5.Action.RISCV64.capacity p initial := congrArg Region.size loan
  have scratch : Discv5.Action.RISCV64.argScratch before = scratch initial := by
    unfold Discv5.Action.RISCV64.argScratch
    change before.regs.get? .x10 = _ at arg
    rw [arg]; rfl
  have countWord := ready_protected_word entry values memory (address := Discv5.Action.RISCV64.countField p initial)
    (fun i hi => .inr (.inr (.inr (data.count i hi))))
  refine ⟨?_, ?_, ?_, buffer, capacity, ?_, ?_⟩
  · unfold stackPointer
    change before.regs.get? .x2 = _ at sp
    rw [sp]; rfl
  · unfold link; rw [ra]; rfl
  · unfold Discv5.Action.RISCV64.scratchField
    rw [scratch]; rfl
  · unfold Discv5.Action.RISCV64.used Discv5.Action.RISCV64.countField
    rw [buffer]
    exact congrArg BitVec.toNat countWord
  · unfold Discv5.Action.RISCV64.size Discv5.Action.RISCV64.argSize
    change before.regs.get? .x12 = _ at size
    rw [size]; rfl

end Discv5.Wakeup.RISCV64
