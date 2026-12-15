import Proofs.Discv5ShellReceiveMacOSArm64ServiceReplies
import Proofs.Discv5ShellReceiveMacOSArm64LocalCalls
import Requirements.Discv5ShellEndpointARM64
import Proofs.Discv5BucketARM64Replay

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive (ReceiveRequest Datagram)
open Discv5.ShellReceive.MacOS.X86_64 (NativeReceive ProcessView)
open Discv5.ShellEndpoint (Sockaddr reference)
open Discv5.ShellEndpoint.ARM64 (fields input)

def nativeSender (s : State) (memory : Memory) : Sockaddr :=
  fields .macos (({s with mem := memory} : State).writeReg64 .x0 (s.readReg64 (.gpr 4)))

structure SenderReceipt {req : ReceiveRequest} (process : ProcessView) (s : State)
    (reply : NativeReceive req) : Prop where
  bytesGranted : ∀ byte ∈ reply.senderBytes, byte.1.val < req.addressCapacity
  translated : ∀ packet, reply.reply = .transferred packet →
    reference (nativeSender s (receiveReturn process s reply).memory) = reference packet.sender
  successfulLength : ∀ packet, reply.reply = .transferred packet →
    ∃ length, reply.returnedLength = some length ∧
      ∀ byte ∈ reply.senderBytes, byte.1.val < length.toNat

theorem fields_agree {entry native : State} (pointer : input entry = input native)
    (same : ∀ n < 24, entry.mem.cells (input entry + BitVec.ofNat 64 n) =
      native.mem.cells (input entry + BitVec.ofNat 64 n)) :
    fields .macos entry = fields .macos native := by
  have block (offset width : Nat) (fits : offset + width ≤ 24) :
      ∀ i < width, entry.mem.cells ((input entry + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i) =
        native.mem.cells ((input entry + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by omega)
  have b1 := same 1 (by decide)
  have b2 := same 2 (by decide)
  have b3 := same 3 (by decide)
  have w4 := Discv5.Bucket.ARM64.read32_agrees fun i hi => (block 4 4 (by decide) i hi).symm
  have q8 := Discv5.Bucket.ARM64.read64_same (block 8 8 (by decide))
  have q16 := Discv5.Bucket.ARM64.read64_same (block 16 8 (by decide))
  simp only [fields, Discv5.ShellEndpoint.ARM64.familyTag,
    Discv5.ShellEndpoint.ARM64.family, if_true, Memory.read8] at *
  rw [← pointer]
  rw [b1, b2, b3, ← w4, q8, q16]

theorem native_endpoint_view {req : ReceiveRequest} {process : ProcessView} {s : State}
    {reply : NativeReceive req} (sender : SenderReceipt process s reply) (packet : Datagram)
    (success : reply.reply = .transferred packet)
    {entry : State} (pointer : input entry = s.readReg64 (.gpr 4))
    (same : ∀ n < 24, entry.mem.cells (input entry + BitVec.ofNat 64 n) =
      (receiveReturn process s reply).memory.cells (input entry + BitVec.ofNat 64 n)) :
    reference (fields .macos entry) = reference packet.sender := by
  let native := ({s with mem := (receiveReturn process s reply).memory} : State).writeReg64
    .x0 (s.readReg64 (.gpr 4))
  have view : fields .macos entry = fields .macos native :=
    fields_agree (pointer.trans (by simp [native, input, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write])) same
  rw [view]
  exact sender.translated packet success

open Discv5.ShellEndpoint.ARM64 (Entry Completed Granted Result Frame Preserved readEndpoint output)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe)

theorem actual_received_sender {req : ReceiveRequest} {process : ProcessView}
    {nativeState : State} {reply : NativeReceive req}
    (sender : SenderReceipt process nativeState reply) (packet : Datagram)
    (success : reply.reply = .transferred packet)
    (base stop : Address) (s : State)
    (pc : s.pc = sitePC base LocalCall.endpoint.slot.val)
    (live : s.status = .Running) (away : s.pc ≠ stop)
    (image : Loaded Linked.words base s.mem)
    (entry : Entry .macos ((linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement) s))
    (pointer : input s = nativeState.readReg64 (.gpr 4))
    (same : ∀ n < 24, s.mem.cells (input s + BitVec.ofNat 64 n) =
      (receiveReturn process nativeState reply).memory.cells (input s + BitVec.ofNat 64 n)) :
    let child := (linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement) s
    ∃ t trace,
      Segment base stop s [observe (.bl LocalCall.endpoint.displacement) s] child ∧
      Completed .macos (LocalCall.endpoint.target base) (LocalCall.endpoint.link base) child trace t ∧
      (∀ obs ∈ trace, Granted child obs) ∧ trace.length ≤ 26 ∧
      t.pc = LocalCall.endpoint.link base ∧ t.sp = s.sp ∧
      t.readReg64 .x0 = (reference packet.sender).1 ∧
      readEndpoint t.mem (output s) = (reference packet.sender).2 ∧ Frame child t ∧ Preserved child t := by
  obtain ⟨call, _, _, _, mem, _, x0, x1⟩ := local_call .endpoint base stop s pc live away image
  obtain ⟨t, trace, wrapper, run, grants, bound, continued, stack, result, frame, preserved⟩ :=
    Sender.actual_call base stop s pc live away image entry
  have source := native_endpoint_view sender packet success (x0.trans pointer)
    (fun n hn => by rw [mem, show input _ = input s from x0]; exact same n hn)
  unfold Result at result
  rw [source, show output _ = output s from x1] at result
  exact ⟨t, trace, wrapper, run, grants, bound, continued, stack, result.1, result.2, frame, preserved⟩

end Discv5.ShellReceive.MacOS.ARM64
