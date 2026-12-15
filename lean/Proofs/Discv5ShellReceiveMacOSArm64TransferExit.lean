import Proofs.Discv5ShellReceiveMacOSArm64TransferFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity tailPadding)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.ARM64 (Completed Granted Frame Preserved readEndpoint)

theorem writable_partial {n : Nat} (m : Memory) (p : Address)
    (data : List (Fin n × UInt8)) (a : Address) (k : Nat) :
    (partialWrite m p data).canWrite a k = m.canWrite a k := by
  induction data generalizing m with
  | nil => rfl
  | cons b bs ih =>
    change (partialWrite (m.write8 _ _) p bs).canWrite a k = _
    rw [ih]; unfold Memory.canWrite; rw [patch_allPerm]

theorem writable_transfer {req : ReceiveRequest} (process : ProcessView) (s : State)
    (reply : NativeReceive req) (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (a : Address) (k : Nat) :
    (receiveReturn process s reply).memory.canWrite a k = s.mem.canWrite a k := by
  simp only [receiveReturn, transfer, ordinaryReturn, Option.elim_none]
  cases reply.returnedLength with
  | none =>
    simp only [Option.elim_none, writable_partial]
    exact Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _
  | some len =>
    simp only [Option.elim_some, Memory.write32]
    unfold Memory.canWrite
    rw [patch_allPerm, patch_allPerm, patch_allPerm, patch_allPerm]
    exact (writable_partial _ _ _ _ _).trans (Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _)

structure DeliveryLoans (base : Address) (s : State) : Prop where
  separate : ∀ a, Within base (4 * Linked.words.length) a →
    ¬ Within (s.readReg64 (.gpr 21)) eventCapacity a
  writable : s.mem.canWrite (s.readReg64 (.gpr 21)) eventCapacity = true
  room : (s.readReg64 (.gpr 21)).toNat + eventCapacity < 2^64
  apart : SavedSeparate s.sp (s.readReg64 (.gpr 21))
  aligned : s.spAligned = true

def senderMemory (s : State) :=
  let out := s.readReg64 (.gpr 21)
  let length := s.readReg64 (.gpr 22)
  if s.readReg64 .x0 = 0 then idleBytes s.mem out 47
  else (((s.mem.write64 (out + 48) length).write64 out (rounded length)).write64 (out + 8) 1).writeBytes
    (out + 56 + length) (List.replicate (tailPadding length.toNat) 0)

theorem receive_transferred_exit {base stop : Address} {exports : String → Address}
    {s : State} {req : ReceiveRequest} {process : ProcessView} {reply : NativeReceive req}
    (abi : ABICompletion) (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (sender : SenderReceipt process s reply) (capacity : req.capacity = packetCapacity)
    (pointer : s.readReg64 (.gpr 4) = s.sp + 64)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = base + 752) (live : s.status = .Running)
    (before : ErrorLoans base stop exports process s.sp (s.readReg64 (.gpr 21)) s.mem)
    (copy : Copyout base s process) (output : DeliveryLoans base s)
    (loans : SenderLoans base (completedReceive base exports process s abi reply)) :
    let r := completedReceive base exports process s abi reply
    let child := senderChild base r
    ∃ stubTrace front suffix tail t,
      Segment base stop s [observe (invocationInstruction receiveImport) s] (beforeReceiveStub base s) ∧
      ImportedExec base (base - Linked.base) receiveImport (beforeReceiveStub base s) stubTrace
        (atReceive base exports s) ∧ stubTrace.length = 3 ∧
      (atReceive base exports s).pc = exports "_recvfrom" ∧
      Segment base stop r front child ∧ front.length = 5 ∧
      Completed .macos (LocalCall.endpoint.target base) (LocalCall.endpoint.link base) child suffix t ∧
      (∀ obs ∈ suffix, Granted child obs) ∧ suffix.length ≤ 26 ∧
      Segment base stop t tail (emittedOutput t) ∧ tail.length ≤ 47 ∧
      t.readReg64 .x0 = (reference packet.sender).1 ∧
      readEndpoint t.mem (s.readReg64 (.gpr 21) + 16) = (reference packet.sender).2 ∧
      Frame child t ∧ t.readReg64 (.gpr 22) = reply.value ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧ t.sp = s.sp ∧
      (emittedOutput t).readReg64 .x0 = 0 ∧ (emittedOutput t).status = .Running ∧
      (if t.readReg64 .x0 = 0 then idleWritten (senderOutput t) else packetPadded (senderOutput t)).sp = t.sp ∧
      (emittedOutput t).mem = senderMemory t := by
  let r := completedReceive base exports process s abi reply
  have post := transferred_copyout reply packet transfer capacity before copy
  have outside := before.idle.outside
  have away : s.pc ≠ stop := by rw [pc]; exact outside ⟨188, by rw [Linked.length]; decide⟩
  obtain ⟨stub, front, suffix, t, call, enter, k, name, setup, n, body, legal, bound, next, stack,
      result, address, frame, preserved, len, event⟩ :=
    native_transfer_to_endpoint abi packet transfer sender capacity pointer before.idle.image
      before.imports slide pc live away post.idle.image (outside receiveSignSlot)
      (fun i => outside (senderArgSlot i)) (outside LocalCall.endpoint.slot) loans
  obtain ⟨_, _, _, _, _, rpc, rsp, _, _, mem⟩ :=
    receive_native_segment before.idle.image before.imports slide pc live away process abi reply
  have saved : OutputLoans base r :=
    ⟨output.separate, (writable_transfer process s reply packet transfer _ _).trans output.writable,
      output.room, output.aligned, post.idle.saved⟩
  have mapped := sender_loaded (r := r) rpc frame post.idle.image output.separate
  have finish := sender_loans (r := r) rpc frame (stack.trans rsp.symm) event saved output.apart
  have fit : (t.readReg64 (.gpr 22)).toNat ≤ 1280 := by
    rw [len, X86_64.NativeReceive.value, transfer, capacity]
    change min 1280 packet.bytes.length % 2^64 ≤ 1280
    have := Nat.min_le_left 1280 packet.bytes.length
    omega
  obtain ⟨tail, m, _, final, status, returned, paddedSP, bytes⟩ := sender_finished mapped preserved.1 next
    (fun i => outside (senderStatusSlot i)) (fun i => outside (idleSlot i))
    (fun i => outside (packetSlot i)) (fun i => outside (padSlot i))
    (fun i => outside (returnSlot i)) finish fit
  exact ⟨stub, front, suffix, tail, t, call, enter, k, name, setup, n, body, legal, bound,
    final, m, result, address, frame, len, event, stack, status, returned, paddedSP, bytes⟩

end Discv5.ShellReceive.MacOS.ARM64
