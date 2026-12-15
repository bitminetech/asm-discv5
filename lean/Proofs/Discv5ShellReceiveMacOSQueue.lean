import Reference.Discv5ShellReceive
import Proofs.Discv5ShellReceiveMacOSAbsoluteClock

namespace Discv5.ShellReceive.MacOSQueue

open Discv5.ShellReceive (DescriptorTable Socket Owns Event validError)

structure Queue where
  fd : UInt64
  identity : Nat
  handler : UInt64
  previousHandler : UInt64

def reserve (table : DescriptorTable) (queue : Queue) : DescriptorTable :=
  fun fd => if fd = queue.fd then some queue.identity else table fd

def release (table : DescriptorTable) (queue : Queue) : DescriptorTable :=
  fun fd => if fd = queue.fd then none else table fd

/-- Allocation is a real shared descriptor-table effect. The selected slot
must be unoccupied, and the identity distinguishes later reuse of its number. -/
structure Fresh (table : DescriptorTable) (queue : Queue) : Prop where
  free : table queue.fd = none
  identityFresh : ∀ fd, table fd ≠ some queue.identity

theorem release_reserved (table : DescriptorTable) (queue : Queue) (fresh : Fresh table queue) :
    release (reserve table queue) queue = table := by
  funext fd
  by_cases same : fd = queue.fd
  · simpa [release, same] using fresh.free.symm
  · simp [release, reserve, same]

def replace (table : DescriptorTable) (fd : UInt64) (value : Option Nat) : DescriptorTable :=
  fun candidate => if candidate = fd then value else table candidate

theorem release_commutes (table : DescriptorTable) (queue : Queue) (fd : UInt64)
    (value : Option Nat) (separate : fd ≠ queue.fd) :
    release (replace table fd value) queue = replace (release table queue) fd value := by
  funext candidate
  by_cases same : candidate = queue.fd
  · subst candidate
    simp [release, replace, Ne.symm separate]
  · by_cases peer : candidate = fd <;> simp [release, replace, same, peer, separate]

theorem reserve_preserves_socket (table : DescriptorTable) (queue : Queue)
    (socket : Socket) (fresh : Fresh table queue) (owner : Owns table socket) :
    Owns (reserve table queue) socket := by
  have separate : socket.descriptor ≠ queue.fd := by
    intro same
    unfold Owns at owner
    rw [same, fresh.free] at owner
    contradiction
  simpa [Owns, reserve, separate] using owner

inductive CancelState where
  | enabled
  | disabled
  deriving DecidableEq

inductive Stage where
  | start
  | disabledForAcquire
  | allocated (queue : Queue)
  | handlerInstalled (queue : Queue)
  | callable (queue : Queue)
  | armed (queue : Queue) (due : Nat)
  | disabledForClose (queue : Queue)
  | handlerRemoved (queue : Queue)
  | detached (queue : Queue)
  | returned
  | cancelled

def activeQueue : Stage → Option Queue
  | .allocated queue | .handlerInstalled queue | .callable queue | .armed queue _
  | .disabledForClose queue | .handlerRemoved queue => some queue
  | _ => none

structure State where
  stage : Stage
  table : DescriptorTable
  cancellation : CancelState
  cleanupHead : UInt64

/-- The handler can run only with cancellation enabled and the private record
installed. Its modeled invocation subsumes native tail-call close, detachment
and the pthread runtime's pop before outer cleanup continues. -/
inductive Ownership (entryCancellation : CancelState) : State → State → Prop
  | disable (table : DescriptorTable) (head : UInt64) :
    Ownership entryCancellation ⟨.start, table, entryCancellation, head⟩
      ⟨.disabledForAcquire, table, .disabled, head⟩
  | allocate (table : DescriptorTable) (queue : Queue) (fresh : Fresh table queue) :
    Ownership entryCancellation ⟨.disabledForAcquire, table, .disabled, queue.previousHandler⟩
      ⟨.allocated queue, reserve table queue, .disabled, queue.previousHandler⟩
  | allocationFailure (table : DescriptorTable) (head : UInt64) (errno : UInt32)
      (valid : validError .macos errno) :
    Ownership entryCancellation ⟨.disabledForAcquire, table, .disabled, head⟩
      ⟨.returned, table, entryCancellation, head⟩
  | install (table : DescriptorTable) (queue : Queue) :
    Ownership entryCancellation ⟨.allocated queue, table, .disabled, queue.previousHandler⟩
      ⟨.handlerInstalled queue, table, .disabled, queue.handler⟩
  | enable (table : DescriptorTable) (queue : Queue) :
    Ownership entryCancellation ⟨.handlerInstalled queue, table, .disabled, queue.handler⟩
      ⟨.callable queue, table, entryCancellation, queue.handler⟩
  | arm (table : DescriptorTable) (queue : Queue) (due : Nat) :
    Ownership entryCancellation ⟨.callable queue, table, entryCancellation, queue.handler⟩
      ⟨.armed queue due, table, entryCancellation, queue.handler⟩
  | abortRegistration (table : DescriptorTable) (queue : Queue) (errno : UInt32)
      (valid : validError .macos errno) :
    Ownership entryCancellation ⟨.callable queue, table, entryCancellation, queue.handler⟩
      ⟨.disabledForClose queue, table, .disabled, queue.handler⟩
  | exitPoll (table : DescriptorTable) (queue : Queue) (due : Nat) :
    Ownership entryCancellation ⟨.armed queue due, table, entryCancellation, queue.handler⟩
      ⟨.disabledForClose queue, table, .disabled, queue.handler⟩
  | unlink (table : DescriptorTable) (queue : Queue) :
    Ownership entryCancellation ⟨.disabledForClose queue, table, .disabled, queue.handler⟩
      ⟨.handlerRemoved queue, table, .disabled, queue.previousHandler⟩
  | detach (table : DescriptorTable) (queue : Queue)
      (owns : table queue.fd = some queue.identity) :
    Ownership entryCancellation ⟨.handlerRemoved queue, table, .disabled, queue.previousHandler⟩
      ⟨.detached queue, release table queue, .disabled, queue.previousHandler⟩
  | restore (table : DescriptorTable) (queue : Queue)
      (detached : table queue.fd ≠ some queue.identity) :
    Ownership entryCancellation ⟨.detached queue, table, .disabled, queue.previousHandler⟩
      ⟨.returned, table, entryCancellation, queue.previousHandler⟩
  | cancelAfterDetach (table : DescriptorTable) (queue : Queue)
      (enabled : entryCancellation = .enabled) (detached : table queue.fd ≠ some queue.identity) :
    Ownership entryCancellation ⟨.detached queue, table, .disabled, queue.previousHandler⟩
      ⟨.cancelled, table, .enabled, queue.previousHandler⟩
  | cancelAfterAllocationFailure (table : DescriptorTable) (head : UInt64) (errno : UInt32)
      (enabled : entryCancellation = .enabled) (valid : validError .macos errno) :
    Ownership entryCancellation ⟨.disabledForAcquire, table, .disabled, head⟩
      ⟨.cancelled, table, .enabled, head⟩
  | cancelBeforeArm (table : DescriptorTable) (queue : Queue)
      (enabled : entryCancellation = .enabled) (owns : table queue.fd = some queue.identity) :
    Ownership entryCancellation ⟨.callable queue, table, entryCancellation, queue.handler⟩
      ⟨.cancelled, release table queue, .enabled, queue.previousHandler⟩
  | cancelArmed (table : DescriptorTable) (queue : Queue) (due : Nat)
      (enabled : entryCancellation = .enabled) (owns : table queue.fd = some queue.identity) :
    Ownership entryCancellation ⟨.armed queue due, table, entryCancellation, queue.handler⟩
      ⟨.cancelled, release table queue, .enabled, queue.previousHandler⟩

theorem active_remains_owned {entry : CancelState} {before after : State} {queue : Queue}
    (step : Ownership entry before after)
    (prior : ∀ q, activeQueue before.stage = some q → before.table q.fd = some q.identity)
    (active : activeQueue after.stage = some queue) :
    after.table queue.fd = some queue.identity := by
  cases step <;> simp_all [activeQueue] <;> simp [reserve]

theorem terminal_cancellation_releases {entry : CancelState} {before after : State} {queue : Queue}
    (step : Ownership entry before after)
    (cancelled : after.stage = .cancelled)
    (active : activeQueue before.stage = some queue) :
    after.table queue.fd = none ∧ after.cleanupHead = queue.previousHandler := by
  cases step <;> simp_all [activeQueue] <;> simp [release]

theorem no_fd_after_detach {entry : CancelState} {before after : State} {queue : Queue}
    (step : Ownership entry before after)
    (detach : after.stage = .detached queue) :
    after.table queue.fd = none ∧ after.cleanupHead = queue.previousHandler := by
  cases step <;> simp_all [release]

end Discv5.ShellReceive.MacOSQueue
