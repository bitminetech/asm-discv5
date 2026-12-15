import Proofs.Discv5ShellReceiveMacOSSelect
import Proofs.Discv5ShellReceiveMacOSQueue
import Proofs.Baseline

namespace Discv5.ShellReceive.MacOS
open MacOSQueue (Queue CancelState release)
open Discv5.ShellReceive (DescriptorTable)
open Discv5.Baseline (Region Address)

structure SelectBuffer where
  extent : Region
  identity : Nat

structure SelectState where
  descriptors : DescriptorTable
  memoryOwner : Address → Option Nat
  cancellation : CancelState
  handlerHead : UInt64
  buffer : Option SelectBuffer

noncomputable def assign (state : SelectState) (buffer : SelectBuffer) : SelectState :=
  open Classical in
  { state with
    memoryOwner := fun p => if buffer.extent.Contains p then some buffer.identity else state.memoryOwner p
    buffer := some buffer }

noncomputable def dispose (state : SelectState) (queue : Queue) : SelectState :=
  open Classical in
  {state with
    descriptors := release state.descriptors queue
    memoryOwner := fun address => match state.buffer with
      | none => state.memoryOwner address
      | some buffer => if buffer.extent.Contains address then none else state.memoryOwner address
    handlerHead := queue.previousHandler
    buffer := none}

theorem select_acquire_release {state : SelectState} {queue : Queue} {buffer : SelectBuffer}
    (before : state.buffer = none)
    (freeMemory : ∀ p, buffer.extent.Contains p → state.memoryOwner p = none) :
    dispose (assign state buffer) queue = dispose state queue := by
  classical
  have memory :
      (fun address =>
        if buffer.extent.Contains address then none
        else (assign state buffer).memoryOwner address) = state.memoryOwner := by
    funext address
    by_cases inside : buffer.extent.Contains address
    · simp [inside, freeMemory address inside]
    · simp [assign, inside]
  unfold dispose
  rw [before]
  change SelectState.mk (release state.descriptors queue) _ state.cancellation
    queue.previousHandler none = _
  rw [show (assign state buffer).buffer = some buffer by rfl, memory]

theorem release_other_memory (state : SelectState) (queue : Queue) (address : Address)
    (separate : ∀ buffer, state.buffer = some buffer → ¬buffer.extent.Contains address) :
    (dispose state queue).memoryOwner address = state.memoryOwner address := by
  cases h : state.buffer with
  | none => simp [dispose, h]
  | some item =>
    have far := separate item h
    simp [dispose, h, far]

theorem released_resources (state : SelectState) (queue : Queue) :
    (dispose state queue).descriptors queue.fd = none ∧
    (dispose state queue).buffer = none ∧
    (dispose state queue).handlerHead = queue.previousHandler := by
  simp [dispose, release]

end Discv5.ShellReceive.MacOS
