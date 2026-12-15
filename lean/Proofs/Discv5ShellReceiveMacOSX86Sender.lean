import Proofs.Discv5ShellReceiveMacOSX86Native
import Proofs.Discv5ShellReceiveMacOSX86LocalCalls
import Requirements.Discv5ShellEndpointX86_64MacOS

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive (ReceiveRequest ReceiveReply senderCapacity)
open Discv5.ShellEndpoint (Sockaddr reference)
open Discv5.ShellEndpoint.X86_64 (fields)

def nativeSender (s : Cpu) (address : Val) : Sockaddr :=
  fields .macos {s with regs := {s.regs with rdi := address}}

/-- Only bytes actually produced by recvfrom are newly written. The Endpoint
callee can ignore padding, flowinfo, scope, and the irrelevant address view.
The profile-specific observed view must resolve to the datagram's sender. -/
structure SenderReceipt {req : ReceiveRequest} (s : Cpu) (reply : NativeReceive req) : Prop where
  bytesGranted : ∀ byte ∈ reply.senderBytes, byte.1.val < req.addressCapacity
  translated : ∀ packet, reply.reply = .transferred packet →
    reference (nativeSender {s with mem := reply.memory s} s.regs.r8) = reference packet.sender
  successfulLength : ∀ packet, reply.reply = .transferred packet →
    ∃ length, reply.returnedLength = some length ∧
      ∀ byte ∈ reply.senderBytes, byte.1.val < length.toNat

theorem native_endpoint_view {req : ReceiveRequest} {s : Cpu} {reply : NativeReceive req}
    (sender : SenderReceipt s reply) (packet : Discv5.ShellReceive.Datagram)
    (success : reply.reply = .transferred packet)
    {entry : Cpu} (pointer : entry.regs.rdi = s.regs.r8)
    (unchanged : ∀ n < 24, entry.mem.read (entry.regs.rdi + BitVec.ofNat 64 n) =
      (reply.memory s).read (entry.regs.rdi + BitVec.ofNat 64 n)) :
    reference (fields .macos entry) = reference packet.sender := by
  have same := sender.translated packet success
  unfold nativeSender at same
  have fieldMatch : fields .macos entry =
      fields .macos {s with mem := reply.memory s, regs := {s.regs with rdi := s.regs.r8}} := by
    have block (off : Nat) (width : Size) (fits : off + width.bytes ≤ 24) :
        entry.mem.readSize width (entry.regs.rdi + BitVec.ofNat 64 off) =
          (reply.memory s).readSize width (entry.regs.rdi + BitVec.ofNat 64 off) := by
      apply Mem.readN_congr
      intro k ksmall
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact unchanged _ (by omega)
    have b1 := block 1 .b (by decide)
    have d4 := block 4 .d (by decide)
    have q8 := block 8 .q (by decide)
    have q16 := block 16 .q (by decide)
    have port2 := unchanged 2 (by decide)
    have port3 := unchanged 3 (by decide)
    simp only [fields, Discv5.ShellEndpoint.X86_64.familyTag,
      Discv5.ShellEndpoint.X86_64.family, Discv5.ShellEndpoint.X86_64.input, if_true]
    rw [← pointer]
    rw [b1, d4, q8, q16, port2, port3]
  rw [fieldMatch]
  exact same

open Discv5.ShellEndpoint.X86_64
  (Entry Completed EventGranted Result Frame Preserved readEndpoint output)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (call_effect)

theorem actual_received_sender {req : ReceiveRequest} {nativeState : Cpu}
    {reply : NativeReceive req} (sender : SenderReceipt nativeState reply)
    (packet : Discv5.ShellReceive.Datagram) (transferred : reply.reply = .transferred packet)
    (base stop : Val) (s : Cpu) (g : Grants)
    (pc : s.rip = pcAt base LocalCall.endpoint.slot) (live : s.ms = none)
    (away : s.rip ≠ stop) (exec : canonical (LocalCall.target base .endpoint) = true)
    (image : loaded s.mem base linkedBody)
    (entry : Entry .macos g (step (instruction LocalCall.endpoint.slot) s))
    (pointer : s.regs.rdi = nativeState.regs.r8)
    (same : ∀ n < 24,
      s.mem.read (s.regs.rdi + BitVec.ofNat 64 n) =
        (reply.memory nativeState).read (s.regs.rdi + BitVec.ofNat 64 n))
    (separate : ∀ n < 24, ∀ k < 8, s.regs.rdi + BitVec.ofNat 64 n ≠
      s.regs.rsp - 8 + BitVec.ofNat 64 k) :
    let child := step (instruction LocalCall.endpoint.slot) s
    ∃ t trace,
      Segment base stop s [observe s (instruction LocalCall.endpoint.slot)] child ∧
      Completed .macos (LocalCall.target base .endpoint) (LocalCall.link base .endpoint) child trace t ∧
      (∀ obs ∈ trace, EventGranted .macos g child obs) ∧ trace.length ≤ 28 ∧
      t.rip = LocalCall.link base .endpoint ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = (reference packet.sender).1 ∧
      readEndpoint t.mem (output s) = (reference packet.sender).2 ∧
      Frame child t.mem ∧ Preserved child t := by
  let child := step (instruction LocalCall.endpoint.slot) s
  have ⟨_, _, _, _, memory⟩ := local_call .endpoint base s pc live exec
  have raw := call_effect s LocalCall.endpoint.displacement live (by rwa [pc, local_call_target])
  have arg₀ : child.regs.rdi = s.regs.rdi := by
    unfold child
    rw [(local_call_encoded .endpoint).1, raw]
    rfl
  have arg₁ : output child = output s := by
    unfold child
    rw [(local_call_encoded .endpoint).1, raw]
    rfl
  have source := native_endpoint_view sender packet transferred (arg₀.trans pointer) (by
    intro n hn
    rw [memory, arg₀]
    exact (Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8 (separate n hn)).trans (same n hn))
  obtain ⟨t, trace, caller, run, grants, bound, continued, stack, result, frame, abi⟩ :=
    Sender.actual_call base stop s g pc live away exec image entry
  unfold Result at result
  rw [source, arg₁] at result
  exact ⟨t, trace, caller, run, grants, bound, continued, stack, result.1, result.2, frame, abi⟩

end Discv5.ShellReceive.MacOS.X86_64
