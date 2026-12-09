import Proofs.Discv5WakeupRISCV64Safety

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

def expected (p : Placement) (s : Machine) : Option Discv5.Wakeup.Record :=
  Discv5.Wakeup.reference (Discv5.Action.RISCV64.capacity p s) (Discv5.Action.RISCV64.used p s)
    (pingAt p s (statePointer p s)) (refreshAt p s (statePointer p s))
    (requestsAt p s (statePointer p s + 233136#64) 32)

def Published (p : Placement) (s final : Machine) (record : Discv5.Wakeup.Record) : Prop :=
  Gpr.read final .a0 = some (Discv5.Action.RISCV64.output p s) ∧
  readWord p final (Discv5.Action.RISCV64.countField p s) = BitVec.ofNat 64 record.reservation.usedAfter ∧
  (∀ i < 16, (view p final).byteAt (Discv5.Action.RISCV64.output p s + BitVec.ofNat 64 i) =
    record.reservation.byte i) ∧
  readWord p final (Discv5.Action.RISCV64.output p s + 16#64) = record.wakeTime

def Result (p : Placement) (s final : Machine) : Prop :=
  match expected p s with
  | none => Gpr.read final .a0 = some 0#64 ∧ ∀ phys, ¬ PrivatePhysical p s phys → final.mem[phys.toNat]? = s.mem[phys.toNat]?
  | some record => Published p s final record ∧ ∀ phys, ¬ PrivatePhysical p s phys → ¬ PublishedPhysical p s phys →
      final.mem[phys.toNat]? = s.mem[phys.toNat]?

theorem reference {p : Placement} {actual : Nat} {s final : Machine} {base : Address} {trace : Transcript}
    (entry : FrameEntry p s base) (data : CallEntryData p actual s base)
    (completed : Completed base s final trace) : Result p s final := by
  have values := outcome entry data completed
  have frame := memory_frame entry data completed
  unfold Result expected Discv5.Wakeup.reference
  rw [show Discv5.Action.reference (Discv5.Action.RISCV64.capacity p s) (Discv5.Action.RISCV64.used p s)
    Discv5.Wakeup.length Discv5.Wakeup.kind = reservation p s from rfl]
  cases h : reservation p s with
  | none => exact ⟨values.1 h, frame.2 h⟩
  | some record =>
    obtain ⟨pointer, deadline, count, header⟩ := values.2 record h
    refine ⟨⟨pointer, count, header, ?_⟩, frame.1⟩
    exact deadline

end Discv5.Wakeup.RISCV64
