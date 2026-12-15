import Proofs.Discv5ShellReceiveMacOSX86ClockPeer
import Proofs.Discv5BucketX86_64Execute
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.Bucket.X86_64 (call_effect read_write_word)

inductive LocalCall where
  | now
  | endpoint
  | cleanup
  deriving DecidableEq

def LocalCall.slot : LocalCall → Slot
  | .now => 10
  | .endpoint => 159
  | .cleanup => 122

def LocalCall.offset : LocalCall → Nat
  | .now => 26
  | .endpoint => 806
  | .cleanup => 635

def LocalCall.displacement : LocalCall → Val
  | .now => -655
  | .endpoint => -1563
  | .cleanup => 276

def LocalCall.target (entry : Val) : LocalCall → Val
  | .now => entry - 624
  | .endpoint => entry - 752
  | .cleanup => entry + 916

def LocalCall.link (entry : Val) (call : LocalCall) : Val :=
  entry + BitVec.ofNat 64 (call.offset + 5)

theorem local_call_encoded (call : LocalCall) :
    instruction call.slot = ⟨.call (.rel call.displacement), 5⟩ ∧
      offset call.slot = call.offset := by
  cases call <;> decide +kernel

theorem local_call_target (call : LocalCall) (entry : Val) :
    pcAt entry call.slot + 5#64 + call.displacement = LocalCall.target entry call := by
  unfold pcAt
  rw [(local_call_encoded call).2]
  cases call <;> simp [LocalCall.offset, LocalCall.target, LocalCall.displacement,
    BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.reduceAdd]

theorem local_call_return (call : LocalCall) (entry : Val) :
    pcAt entry call.slot + 5#64 = LocalCall.link entry call := by
  unfold pcAt LocalCall.link
  rw [(local_call_encoded call).2, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem local_call (call : LocalCall) (entry : Val) (s : Cpu)
    (pc : s.rip = pcAt entry call.slot) (live : s.ms = none)
    (exec : canonical (LocalCall.target entry call) = true) :
    let t := step (instruction call.slot) s
    t.rip = LocalCall.target entry call ∧ t.regs.rsp = s.regs.rsp - 8 ∧
      t.mem.readSize .q t.regs.rsp = LocalCall.link entry call ∧ t.ms = none ∧
      t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (LocalCall.link entry call) := by
  have target : s.rip + 5#64 + call.displacement = LocalCall.target entry call := by
    rw [pc, local_call_target]
  have ret : s.rip + 5#64 = LocalCall.link entry call := by rw [pc, local_call_return]
  have executable : canonical (s.rip + 5#64 + call.displacement) = true := by rwa [target]
  rw [(local_call_encoded call).1, call_effect s call.displacement live executable, target, ret]
  have memory := read_write_word s.mem (s.regs.rsp - 8) (LocalCall.link entry call)
  exact ⟨rfl, rfl, memory, live, rfl⟩

namespace Now
open Discv5.ShellNow.X86_64.MacOS
set_option maxRecDepth 4096

theorem actual_call (base stop api : Val) (s : Cpu) (g : Grants) (c : Completion)
    (pc : s.rip = pcAt base LocalCall.now.slot) (live : s.ms = none)
    (away : s.rip ≠ stop) (exec : canonical (LocalCall.target base .now) = true)
    (image : loaded s.mem base linkedBody)
    (entry : Entry g api (step (instruction LocalCall.now.slot) s)) :
    let child := step (instruction LocalCall.now.slot) s
    ∃ t trace,
      Segment base stop s [observe s (instruction LocalCall.now.slot)] child ∧
      Replay api (LocalCall.link base .now) c child trace t ∧
      (∀ obs ∈ trace, Granted g api child obs) ∧ trace.length ≤ 9 ∧
      child.rip = LocalCall.target base .now ∧ t.rip = LocalCall.link base .now ∧
      t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = Discv5.ShellNow.System.reference (.macosNanoseconds c.value) ∧ Frame child t ∧ Preserved child t := by
  let child := step (instruction LocalCall.now.slot) s
  obtain ⟨childPC, childSP, childLink, _, _⟩ := local_call .now base s pc live exec
  have link : continuation child = LocalCall.link base .now := childLink
  let verified := _root_.X86_64.MacOS.discv5_shell_now.equal
  obtain ⟨t, trace, finished, bound, _, _⟩ := verified.termination g api c child entry
  have result := verified.reference g api c child t trace entry finished
  have abi := verified.abi g api c child t trace entry finished
  have safety := verified.memorySafety g api c child t trace entry finished
  have body : Replay api (LocalCall.link base .now) c child trace t := by
    simpa only [link] using finished.1
  have stack : t.regs.rsp = s.regs.rsp := by
    rw [abi.2.2.1, childSP]
    exact BitVec.sub_add_cancel _ _
  exact ⟨t, trace, actual_step live away image LocalCall.now.slot pc, body, safety.1, bound, childPC,
    abi.2.1.trans link, stack, result, safety.2, abi⟩

end Now

namespace Sender
open Discv5.ShellEndpoint.X86_64
set_option maxRecDepth 4096

theorem actual_call (base stop : Val) (s : Cpu) (g : Discv5.Zero.X86_64.Grants)
    (pc : s.rip = pcAt base LocalCall.endpoint.slot) (live : s.ms = none)
    (away : s.rip ≠ stop) (exec : canonical (LocalCall.target base .endpoint) = true)
    (image : loaded s.mem base linkedBody)
    (entry : Entry .macos g (step (instruction LocalCall.endpoint.slot) s)) :
    let child := step (instruction LocalCall.endpoint.slot) s
    ∃ t trace,
      Segment base stop s [observe s (instruction LocalCall.endpoint.slot)] child ∧
      Completed .macos (LocalCall.target base .endpoint) (LocalCall.link base .endpoint) child trace t ∧
      (∀ obs ∈ trace, EventGranted .macos g child obs) ∧ trace.length ≤ 28 ∧
      t.rip = LocalCall.link base .endpoint ∧ t.regs.rsp = s.regs.rsp ∧
      Result .macos child t ∧ Frame child t.mem ∧ Preserved child t := by
  let child := step (instruction LocalCall.endpoint.slot) s
  obtain ⟨childPC, childSP, childLink, _, _⟩ := local_call .endpoint base s pc live exec
  have link : continuation child = LocalCall.link base .endpoint := childLink
  let verified := _root_.X86_64.MacOS.discv5_shell_endpoint.equal
  obtain ⟨t, trace, finished, bound, _⟩ := verified.termination g child entry
  have result := verified.reference g child t trace entry finished
  have abi := verified.abi g child t trace entry finished
  have safety := verified.memorySafety g child t trace entry finished
  have body : Completed .macos (LocalCall.target base .endpoint) (LocalCall.link base .endpoint)
      child trace t := by
    have boundPC : child.rip = LocalCall.target base .endpoint := childPC
    simpa only [boundPC, link] using finished
  have stack : t.regs.rsp = s.regs.rsp := by
    rw [abi.2.2.1, childSP]
    exact BitVec.sub_add_cancel _ _
  exact ⟨t, trace, actual_step live away image LocalCall.endpoint.slot pc, body, safety.1, bound,
    abi.2.1.trans link, stack, result, safety.2, abi⟩

end Sender

end Discv5.ShellReceive.MacOS.X86_64
