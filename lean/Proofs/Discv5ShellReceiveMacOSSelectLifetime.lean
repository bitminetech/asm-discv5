import Proofs.Discv5ShellReceiveMacOSCleanupEffects

namespace Discv5.ShellReceive.MacOS

open Discv5.Baseline (Address)
open Discv5.ShellReceive (DescriptorTable Socket Owns)
open MacOSQueue (CancelState Queue Fresh reserve release_reserved Ownership)

namespace Lifetime

def before (table : DescriptorTable) (owners : Address → Option Nat) (old : CancelState)
    (q : Queue) : SelectState :=
  ⟨table, owners, old, q.previousHandler, none⟩

def installed (table : DescriptorTable) (owners : Address → Option Nat) (old : CancelState)
    (q : Queue) : SelectState :=
  ⟨reserve table q, owners, old, q.handler, none⟩

variable {table : DescriptorTable} {owners : Address → Option Nat} {old : CancelState}
    {q : Queue} {socket : Socket} {b : SelectBuffer}

structure Restores (live : SelectState) (table : DescriptorTable) (owners : Address → Option Nat)
    (old : CancelState) (q : Queue) (socket : Socket) : Prop where
  socketLive : Owns live.descriptors socket
  queueLive : live.descriptors q.fd = some q.identity
  handler : live.handlerHead = q.handler
  afterFree : (freeSelect (unlinkCleanup live q)).descriptors q.fd = some q.identity
  normal : closeCleanup (freeSelect (unlinkCleanup live q)) q = before table owners old q
  canceled : unlinkCleanup (closeCleanup (freeSelect (disableForExit live)) q) q =
    disableForExit (before table owners old q)
  socketAfter : Owns (before table owners old q).descriptors socket

theorem restored {live : SelectState} (fresh : Fresh table q) (socketOwned : Owns table socket)
    (fds : live.descriptors = reserve table q) (head : live.handlerHead = q.handler)
    (released : dispose live q = dispose (installed table owners old q) q) :
    Restores live table owners old q socket := by
  have held : live.descriptors q.fd = some q.identity := by simp [fds, reserve]
  have done : dispose live q = before table owners old q := by
    rw [released]
    simp only [dispose, installed, before, release_reserved _ _ fresh]
  refine ⟨?_, held, head, free_preserves_live_queue _ _ held,
    (callback_effect live q).trans done, ?_, socketOwned⟩
  · rw [fds]
    exact MacOSQueue.reserve_preserves_socket _ _ _ fresh socketOwned
  · rw [cancellation_cleanup, done]

theorem no_buffer (old : CancelState) (owners : Address → Option Nat)
    (fresh : Fresh table q) (socketOwned : Owns table socket) :
    Restores (installed table owners old q) table owners old q socket :=
  restored fresh socketOwned rfl rfl rfl

theorem with_buffer (old : CancelState) (fresh : Fresh table q) (socketOwned : Owns table socket)
    (available : ∀ a, b.extent.Contains a → owners a = none) :
    let active := assign (installed table owners old q) b
    (∀ a, b.extent.Contains a → active.memoryOwner a = some b.identity) ∧
    (∀ a, ¬b.extent.Contains a → active.memoryOwner a = owners a) ∧
    Restores active table owners old q socket := by
  classical
  refine ⟨?_,?_,restored fresh socketOwned rfl rfl (select_acquire_release rfl available)⟩
  · intro a inside
    simp [assign,inside]
  · intro a outside
    simp [assign,outside,installed]

theorem cancel_armed (due : Nat) (enabled : old = .enabled) (fresh : Fresh table q) :
    Ownership old ⟨.armed q due,reserve table q,old,q.handler⟩
      ⟨.cancelled,table,.enabled,q.previousHandler⟩ := by
  have step := Ownership.cancelArmed (reserve table q) q due enabled (by simp [reserve])
  rwa [release_reserved _ _ fresh] at step

theorem cancel_before_arm (enabled : old = .enabled) (fresh : Fresh table q) :
    Ownership old ⟨.callable q,reserve table q,old,q.handler⟩
      ⟨.cancelled,table,.enabled,q.previousHandler⟩ := by
  have step := Ownership.cancelBeforeArm (reserve table q) q enabled (by simp [reserve])
  rwa [release_reserved _ _ fresh] at step

end Lifetime

end Discv5.ShellReceive.MacOS
