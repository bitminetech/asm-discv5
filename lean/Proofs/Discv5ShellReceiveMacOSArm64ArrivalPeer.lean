import Proofs.Discv5ShellReceiveMacOSArm64Arrival

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {base stop binder api a : Address} {i : Image (BitVec 32)}
    {s t : State} {xs : List Observation} {pending : Bool}

def RouteApart (base : Address) (i : Image (BitVec 32)) (s : State) (pending : Bool) (a : Address) : Prop :=
  if pending then FirstApart (base-Linked.base) s.sp i a else StubApart (base-Linked.base) i a

theorem route_length (base : Address) (i : Image (BitVec 32)) (s : State) (pending : Bool) :
    (route base i s pending).length = if pending then 11 else 3 := by
  cases pending <;> rfl

theorem RouteApart.safe (h : RouteApart base i s pending a) :
    ∀ o ∈ route base i s pending, Independent a o := by
  cases pending with
  | true => exact FirstApart.safe h
  | false => exact StubApart.safe h

theorem Transfer.prefix (h : Transfer base stop binder api i pending s xs t)
    (safe : ∀ o ∈ xs, Independent a o) (byte : BitVec 8) (n : Nat) :
    ∃ mid, LinkedRun base stop s (xs.take n) mid ∧
      LinkedRun base stop (patch s a byte) (xs.take n) (patch mid a byte) := by
  have path : ∃ u, LinkedRun base stop s xs u := by
    cases pending with
    | false => exact ⟨t,h⟩
    | true =>
      change Handoff base stop binder api i s xs t at h
      obtain ⟨w,run,_⟩ := h
      exact ⟨w,run⟩
  obtain ⟨_,full⟩ := path
  obtain ⟨mid,front,_⟩ := Retired.cut full n
  exact ⟨mid,front,LinkedRun.commute front byte fun o mem => safe o (List.mem_of_mem_take mem)⟩

theorem SlotState.peer (h : SlotState base binder api i s pending)
    (safe : RouteApart base i s pending a) (stop : Address) (byte : BitVec 8) :
    let t := arrival base binder api i s pending
    let xs := route base i s pending
    Transfer base stop binder api i pending s xs t ∧
      Transfer base stop binder api i pending (patch s a byte) xs (patch t a byte) ∧
      t.mem.cells a = s.mem.cells a ∧
      ∀ n, ∃ mid, LinkedRun base stop s (xs.take n) mid ∧
        LinkedRun base stop (patch s a byte) (xs.take n) (patch mid a byte) := by
  have pair : Transfer base stop binder api i pending s (route base i s pending)
        (arrival base binder api i s pending) ∧
      Transfer base stop binder api i pending (patch s a byte) (route base i s pending)
        (patch (arrival base binder api i s pending) a byte) ∧
      (arrival base binder api i s pending).mem.cells a = s.mem.cells a := by
    cases h with
    | lazyBind f => exact f.handoff safe api stop byte
    | bound r =>
      have run := (trampoline_exact (base := base) r.executable r.pointer r.image r.live r.aligned r.pc).block
        (stop := stop) r.image
      exact ⟨run,LinkedRun.commute run byte safe.safe,rfl⟩
  exact ⟨pair.1,pair.2.1,pair.2.2,pair.1.prefix safe.safe byte⟩

end Binding

end Discv5.ShellReceive.MacOS.ARM64
