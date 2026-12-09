import Proofs.Discv5WakeupRISCV64FirstReturn

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access view)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

structure PublishedRecord where
  count : Address
  header : Fin 16 → BitVec 8
  deadline : Address

def recordObservation (p : Placement) (s final : Machine) : Option PublishedRecord :=
  (expected p s).map fun _ =>
    ⟨readWord p final (Discv5.Action.RISCV64.countField p s),
      fun i => (view p final).byteAt (Discv5.Action.RISCV64.output p s + BitVec.ofNat 64 i.val),
      readWord p final (Discv5.Action.RISCV64.output p s + 16#64)⟩

def advertisedRecord (record : Option Discv5.Wakeup.Record) : Option PublishedRecord :=
  record.map fun r => ⟨BitVec.ofNat 64 r.reservation.usedAfter, fun i => r.reservation.byte i.val, r.wakeTime⟩

theorem record_observation {p : Placement} {actual : Nat} {s final : Machine} {base : Address} {trace : Transcript}
    (entry : FrameEntry p s base) (data : CallEntryData p actual s base)
    (completed : Completed base s final trace) : recordObservation p s final = advertisedRecord (expected p s) := by
  have result := reference entry data completed
  unfold Result at result
  unfold recordObservation advertisedRecord
  cases h : expected p s with
  | none => rfl
  | some r =>
    rw [h] at result
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨_, count, header, deadline⟩ := result.1
    rw [count, deadline]
    congr 1
    funext i
    exact header i.val i.isLt

def Cost (wrapper : Access → Nat) (action : Discv5.Action.RISCV64.Transcript → Nat) (trace : Transcript) : Nat :=
  ((trace.before ++ trace.after).map wrapper).sum + action trace.action

theorem disclosure {p q : Placement} {actual otherActual : Nat} {s t u v : Machine} {base : Address}
    {trace other : Transcript} (one : FrameEntry p s base) (oneData : CallEntryData p actual s base)
    (two : FrameEntry q t base) (twoData : CallEntryData q otherActual t base)
    (common : SamePublic p q s t) (sameExpected : expected p s = expected q t)
    (left : Completed base s u trace) (right : Completed base t v other) :
    trace = other ∧ recordObservation p s u = recordObservation q t v := by
  refine ⟨public_trace one oneData two twoData common left right, ?_⟩
  rw [record_observation one oneData left, record_observation two twoData right, sameExpected]

theorem timing (wrapper : Access → Nat) (action : Discv5.Action.RISCV64.Transcript → Nat)
    {p q : Placement} {actual otherActual : Nat} {s t u v : Machine} {base : Address}
    {trace other : Transcript} (one : FrameEntry p s base) (oneData : CallEntryData p actual s base)
    (two : FrameEntry q t base) (twoData : CallEntryData q otherActual t base)
    (common : SamePublic p q s t) (left : Completed base s u trace) (right : Completed base t v other) :
    Cost wrapper action trace = Cost wrapper action other := by
  rw [public_trace one oneData two twoData common left right]

end Discv5.Wakeup.RISCV64
