import Proofs.Discv5ShellReceiveMacOSSelectOwnership

namespace Discv5.ShellReceive.MacOS
open MacOSQueue (Queue CancelState release)
open Discv5.ShellReceive (DescriptorTable)
open Discv5.Baseline (Address)

/-- The cleanup callback first frees the optional select buffer, then closes
the private descriptor. They are separate native effects and may interleave
with unrelated peers. The thread cleanup head is restored before the normal callback, and after the callback when
libpthread dispatches cancellation with cancellation disabled. -/
def unlinkCleanup (s : SelectState) (queue : Queue) : SelectState :=
  { s with handlerHead := queue.previousHandler }

noncomputable def freeSelect (s : SelectState) : SelectState :=
  open Classical in
  { s with
    memoryOwner := fun address => match s.buffer with
      | none => s.memoryOwner address
      | some buffer => if buffer.extent.Contains address then none else s.memoryOwner address
    buffer := none }

def closeCleanup (s : SelectState) (queue : Queue) : SelectState :=
  { s with descriptors := release s.descriptors queue }

theorem callback_effect (s : SelectState) (queue : Queue) :
    closeCleanup (freeSelect (unlinkCleanup s queue)) queue = dispose s queue := rfl

def disableForExit (s : SelectState) : SelectState :=
  {s with cancellation := .disabled}

theorem cancellation_callback_keeps_head (s : SelectState) (queue : Queue)
    (installed : s.handlerHead = queue.handler) :
    (closeCleanup (freeSelect (disableForExit s)) queue).handlerHead = queue.handler := installed

theorem cancellation_cleanup (s : SelectState) (queue : Queue) :
    unlinkCleanup (closeCleanup (freeSelect (disableForExit s)) queue) queue =
      disableForExit (dispose s queue) := rfl

theorem free_preserves_live_queue (s : SelectState) (queue : Queue)
    (owned : s.descriptors queue.fd = some queue.identity) :
    (freeSelect (unlinkCleanup s queue)).descriptors queue.fd = some queue.identity := owned

def peerDescriptor (s : SelectState) (fd : UInt64) (slot : Option Nat) : SelectState :=
  { s with descriptors := MacOSQueue.replace s.descriptors fd slot }

def peerMemory (s : SelectState) (address : Address) (owner : Option Nat) : SelectState :=
  open Classical in
  { s with memoryOwner := fun p => if p = address then owner else s.memoryOwner p }

theorem free_peer_descriptor (s : SelectState) (fd : UInt64) (slot : Option Nat) :
    freeSelect (peerDescriptor s fd slot) = peerDescriptor (freeSelect s) fd slot := rfl

theorem close_peer_descriptor (s : SelectState) (queue : Queue) (fd : UInt64)
    (slot : Option Nat) (separate : fd ≠ queue.fd) :
    closeCleanup (peerDescriptor s fd slot) queue =
      peerDescriptor (closeCleanup s queue) fd slot := by
  unfold closeCleanup peerDescriptor
  rw [MacOSQueue.release_commutes _ _ _ _ separate]

theorem free_peer_memory (s : SelectState) (address : Address) (owner : Option Nat)
    (separate : ∀ buffer, s.buffer = some buffer → ¬buffer.extent.Contains address) :
    freeSelect (peerMemory s address owner) = peerMemory (freeSelect s) address owner := by
  classical
  have mem : (freeSelect (peerMemory s address owner)).memoryOwner =
      (peerMemory (freeSelect s) address owner).memoryOwner := by
    funext p
    by_cases same : p = address
    · subst p
      cases h : s.buffer with
      | none => simp [freeSelect, peerMemory, h]
      | some buffer => simp [freeSelect, peerMemory, h, separate buffer h]
    · cases h : s.buffer <;> simp [freeSelect, peerMemory, h, same]
  cases s
  simp only [freeSelect, peerMemory] at mem ⊢
  rw [mem]

theorem close_peer_memory (s : SelectState) (queue : Queue)
    (address : Address) (owner : Option Nat) :
    closeCleanup (peerMemory s address owner) queue =
      peerMemory (closeCleanup s queue) address owner := rfl

end Discv5.ShellReceive.MacOS
