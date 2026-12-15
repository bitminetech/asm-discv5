import Proofs.Discv5ShellReceiveMacOSX86Arrival

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {base stop binder api a : Val} {i : Image UInt8}
    {s t : Cpu} {xs : List Access} {pending : Bool}

def RouteApart (base : Val) (i : Image UInt8) (s : Cpu) (pending : Bool) (a : Val) : Prop :=
  if pending then FirstApart base s.regs.rsp i a else StubApart base i a

theorem route_length (base : Val) (i : Image UInt8) (s : Cpu) (pending : Bool) :
    (route base i s pending).length = if pending then 6 else 1 := by
  cases pending <;> rfl

theorem RouteApart.safe (h : RouteApart base i s pending a) :
    ∀ o ∈ route base i s pending, Independent a o := by
  cases pending with
  | true => exact FirstApart.safe h
  | false =>
    intro o mem
    change o ∈ [trampolineTrace base i] at mem
    rw [List.mem_singleton] at mem
    rw [mem]
    exact StubApart.safe h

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
    (safe : RouteApart base i s pending a) (stop : Val) (byte : BitVec 8) :
    let t := arrival base api i s pending
    let xs := route base i s pending
    Transfer base stop binder api i pending s xs t ∧
      Transfer base stop binder api i pending (patch s a byte) xs (patch t a byte) ∧
      t.mem.read a = s.mem.read a ∧
      ∀ n, ∃ mid, LinkedRun base stop s (xs.take n) mid ∧
        LinkedRun base stop (patch s a byte) (xs.take n) (patch mid a byte) := by
  have pair : Transfer base stop binder api i pending s (route base i s pending)
        (arrival base api i s pending) ∧
      Transfer base stop binder api i pending (patch s a byte) (route base i s pending)
        (patch (arrival base api i s pending) a byte) ∧
      (arrival base api i s pending).mem.read a = s.mem.read a := by
    cases h with
    | lazyBind f => exact f.handoff safe api stop byte
    | bound r =>
      have run := r.run.block
        (stop := stop) r.image
      exact ⟨run,LinkedRun.commute run byte safe.safe,rfl⟩
  exact ⟨pair.1,pair.2.1,pair.2.2,pair.1.prefix safe.safe byte⟩

end Binding

end Discv5.ShellReceive.MacOS.X86_64
