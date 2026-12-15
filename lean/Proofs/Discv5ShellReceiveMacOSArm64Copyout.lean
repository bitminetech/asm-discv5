import Proofs.Discv5ShellReceiveMacOSArm64ReceiveFailure

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (ReceiveRequest packetCapacity senderCapacity)
open Discv5.ShellReceive.MacOS.Imports (armImages)

def WritableSite (base a : Address) : Prop :=
  (∀ i : Slot, Apart a (sitePC base i.val) 4) ∧
  (∀ i ∈ armImages, ∀ n : Fin 3,
    Apart a (i.trampoline + BitVec.ofNat 64 (4 * n.val) + (base - Linked.base)) 4) ∧
  ∀ i ∈ armImages, Apart a (i.pointerSlot + (base - Linked.base)) 8

def WritableSpan (base p : Address) (n : Nat) :=
  ∀ j < n, WritableSite base (p + BitVec.ofNat 64 j)

structure ErrorLoans (base stop : Address) (exports : String → Address)
    (process : ProcessView) (sp event : Address) (m : Memory) : Prop where
  idle : IdleLoans base stop m sp event
  imports : ResolvedImports (base - Linked.base) exports m
  readable : m.canRead process.errnoAddress 4 = true

variable {base stop sp event a : Address} {exports : String → Address}
    {process : ProcessView} {m : Memory}

theorem ErrorLoans.byte (h : ErrorLoans base stop exports process sp event m)
    (outside : WritableSite base a) (value : BitVec 8) :
    ErrorLoans base stop exports process sp event (m.write8 a value) := by
  refine ⟨⟨?_, h.idle.outside, h.idle.separate, ?_, ?_⟩,
    imports_peer h.imports a value outside.2.1 outside.2.2, ?_⟩
  · intro i
    obtain ⟨aligned, execute, raw⟩ := h.idle.image i
    refine ⟨aligned, ?_, (patch_read32 _ _ _ _ (outside.1 i)).trans raw⟩
    unfold Memory.canExec
    rw [patch_allPerm]
    exact execute
  · unfold Memory.canWrite
    rw [patch_allPerm]
    exact h.idle.writable
  · intro i
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read m a _ [value] _ (h.idle.saved i)
  · exact Discv5.Bucket.ARM64.write_bytes_preserves_read m a _ [value] _ h.readable

theorem ErrorLoans.word (h : ErrorLoans base stop exports process sp event m)
    (apart : WritableSpan base a 4) (word : BitVec 32) :
    ErrorLoans base stop exports process sp event (m.write32 a word) := by
  unfold Memory.write32
  exact (((h.byte (apart 0 (by decide)) _).byte (apart 1 (by decide)) _).byte
    (apart 2 (by decide)) _).byte (apart 3 (by decide)) _

theorem ErrorLoans.partialStore {n : Nat} (h : ErrorLoans base stop exports process sp event m)
    (apart : WritableSpan base a n) (bytes : List (Fin n × UInt8)) :
    ErrorLoans base stop exports process sp event (partialWrite m a bytes) := by
  induction bytes generalizing m with
  | nil => exact h
  | cons b bs ih => exact ih (h.byte (apart b.1.val b.1.isLt) b.2.toBitVec)

structure Copyout (base : Address) (s : State) (process : ProcessView) : Prop where
  payload : WritableSpan base (s.readReg64 .x1) packetCapacity
  sender : WritableSpan base (s.readReg64 (.gpr 4)) senderCapacity
  length : WritableSpan base (s.readReg64 (.gpr 5)) 4
  errno : WritableSpan base process.errnoAddress 4

theorem failed_copyout {s : State} {req : ReceiveRequest} (reply : NativeReceive req)
    {errno writes} (failed : reply.reply = .failed errno writes)
    (h : ErrorLoans base stop exports process sp event s.mem)
    (grant : Copyout base s process) :
    ErrorLoans base stop exports process sp event (receiveReturn process s reply).memory := by
  have sender := (h.partialStore grant.payload writes).partialStore grant.sender reply.senderBytes
  simp only [receiveReturn, failed, ordinaryReturn, Option.elim_some]
  cases reply.returnedLength with
  | none => exact sender.word grant.errno _
  | some size => exact (sender.word grant.length size.toBitVec).word grant.errno _

end Discv5.ShellReceive.MacOS.ARM64
