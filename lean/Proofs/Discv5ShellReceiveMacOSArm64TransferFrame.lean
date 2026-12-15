import Proofs.Discv5ShellReceiveMacOSArm64DatagramExit
import Proofs.Discv5ShellReceiveMacOSArm64Delivery
import Proofs.Discv5ShellReceiveMacOSArm64ReceiveNative

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity)

variable {base stop sp event a : Address} {exports : String → Address}
    {process : ProcessView} {m : Memory}

theorem ErrorLoans.bytes (h : ErrorLoans base stop exports process sp event m)
    (data : List (BitVec 8)) (free : WritableSpan base a data.length) :
    ErrorLoans base stop exports process sp event (m.writeBytes a data) := by
  induction data generalizing m a with
  | nil => exact h
  | cons b bs ih =>
    have out : WritableSite base a := by simpa using free 0 (by simp)
    apply ih (h.byte out b)
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact free (1+j) (by simp; omega)

theorem transferred_copyout {s : State} {req : ReceiveRequest} (reply : NativeReceive req)
    (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (size : req.capacity = packetCapacity) (h : ErrorLoans base stop exports process sp event s.mem)
    (grant : Copyout base s process) :
    ErrorLoans base stop exports process sp event (receiveReturn process s reply).memory := by
  let data := (packet.bytes.take req.capacity).map UInt8.toBitVec
  have room : data.length ≤ packetCapacity := by
    simp only [data, List.length_map, List.length_take, size]
    exact Nat.min_le_left ..
  have payload := h.bytes data (fun j hj => grant.payload j (Nat.lt_of_lt_of_le hj room))
  have sender := payload.partialStore grant.sender reply.senderBytes
  simp only [receiveReturn, transfer, ordinaryReturn, Option.elim_none]
  cases reply.returnedLength with
  | none => exact sender
  | some len => exact sender.word grant.length len.toBitVec

open Discv5.ENREndpoint.ARM64 (allPerm_same canRead_same canWrite_frame read32_same)
open Discv5.ShellEndpoint.ARM64 (Frame output)

def senderChild (base : Address) (r : State) :=
  (linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement) (senderCallState base r)

theorem sender_frame {r t : State} (pc : r.pc = sitePC base receiveSignSlot.val)
    (frame : Frame (senderChild base r) t) :
    Discv5.ENREndpoint.ARM64.Frame (r.readReg64 (.gpr 21) + 16) r.mem t.mem := by
  obtain ⟨_, mem, _, _, _, arg, _⟩ := sender_call_state base r pc
  change Discv5.ENREndpoint.ARM64.Frame ((senderCallState base r).readReg64 .x1)
    (senderCallState base r).mem t.mem at frame
  rwa [arg, mem] at frame

theorem sender_loaded {r t : State} (pc : r.pc = sitePC base receiveSignSlot.val)
    (frame : Frame (senderChild base r) t)
    (image : Loaded Linked.words base r.mem)
    (apart : ∀ a, Within base (4 * Linked.words.length) a →
      ¬ Within (r.readReg64 (.gpr 21)) eventCapacity a) :
    Loaded Linked.words base t.mem := by
  have stable := sender_frame pc frame
  intro i
  obtain ⟨aligned, executable, code⟩ := image i
  have same (k : Nat) (hk : k < 4) :
      t.mem.cells (sitePC base i.val + BitVec.ofNat 64 k) =
        r.mem.cells (sitePC base i.val + BitVec.ofNat 64 k) := by
    apply stable.1
    rintro ⟨j, hj, hit⟩
    apply apart (sitePC base i.val + BitVec.ofNat 64 k)
      ⟨4*i.val+k, by have := i.isLt; omega, by simp [sitePC, BitVec.ofNat_add, BitVec.add_assoc]⟩
    refine ⟨16+j, by unfold eventCapacity; omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hit
  exact ⟨aligned, (allPerm_same _ _ _ same).trans executable, (read32_same _ same).trans code⟩

def SavedSeparate (sp event : Address) : Prop :=
  ∀ i : Fin 8, ∀ j < 8,
    ¬ Within (event + 16) 32 (sp + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j)

theorem sender_loans {r t : State} (pc : r.pc = sitePC base receiveSignSlot.val)
    (frame : Frame (senderChild base r) t)
    (stack : t.sp = r.sp) (dest : t.readReg64 (.gpr 21) = r.readReg64 (.gpr 21))
    (loans : OutputLoans base r) (apart : SavedSeparate r.sp (r.readReg64 (.gpr 21))) :
    OutputLoans base t := by
  have stable := sender_frame pc frame
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dest]; exact loans.separate
  · rw [dest, canWrite_frame stable]; exact loans.writable
  · rw [dest]; exact loans.nonWrapping
  · unfold State.spAligned; rw [stack]; exact loans.aligned
  · intro i
    rw [stack]
    exact (canRead_same _ _ (fun j hj => stable.1 _ (apart i j hj))).trans (loans.saved i)

end Discv5.ShellReceive.MacOS.ARM64
