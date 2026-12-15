import Proofs.Discv5ShellReceiveMacOSArm64Segment
import Proofs.Discv5ShellReceiveMacOSArm64EndpointPeer
import Proofs.Discv5ShellReceiveMacOSArm64ClockPeer

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe Observation)

inductive LocalCall where
  | now | endpoint | cleanup
  deriving DecidableEq

set_option maxRecDepth 4096 in
def LocalCall.slot : LocalCall → Slot
  | .now => ⟨8, by rw [Linked.length]; decide⟩
  | .endpoint => ⟨193, by rw [Linked.length]; decide⟩
  | .cleanup => ⟨154, by rw [Linked.length]; decide⟩

def LocalCall.displacement : LocalCall → Address
  | .now => -704
  | .endpoint => -1588
  | .cleanup => 276

def LocalCall.target (entry : Address) : LocalCall → Address
  | .now => entry - 672
  | .endpoint => entry - 816
  | .cleanup => entry + 892

def LocalCall.link (entry : Address) (call : LocalCall) : Address :=
  sitePC entry call.slot.val + 4

theorem local_call_encoded (call : LocalCall) :
    decode Linked.words[call.slot.val] = some (.bl call.displacement) := by
  cases call <;> decide +kernel

theorem local_call_target (call : LocalCall) (base : Address) :
    sitePC base call.slot.val + call.displacement = call.target base := by
  cases call <;> simp [LocalCall.slot, LocalCall.displacement, LocalCall.target, sitePC,
    BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.reduceAdd]

theorem local_call (call : LocalCall) (base stop : Address) (s : State)
    (pc : s.pc = sitePC base call.slot.val)
    (live : s.status = .Running) (away : s.pc ≠ stop)
    (image : Loaded Linked.words base s.mem) :
    let i := Instr.bl call.displacement
    let t := (linkedProgram base).evalInst i s
    Segment base stop s [observe i s] t ∧
      t.pc = call.target base ∧ t.readReg64 .lr = call.link base ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 := by
  refine ⟨linked_step image live away call.slot pc (local_call_encoded call), ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · change s.pc + call.displacement = _
    rw [pc, local_call_target]
  · simp [Program.evalInst, execInstWithSvc, LocalCall.link, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write, pc]
  · rfl
  · rfl

namespace Now
open Discv5.ShellNow.ARM64.System

theorem actual_call (base stop api : Address) (s : State) (c : Completion)
    (pc : s.pc = sitePC base LocalCall.now.slot.val)
    (live : s.status = .Running) (away : s.pc ≠ stop)
    (image : Loaded Linked.words base s.mem)
    (entry : Entry .macos api ((linkedProgram base).evalInst (.bl LocalCall.now.displacement) s)) :
    let child := (linkedProgram base).evalInst (.bl LocalCall.now.displacement) s
    ∃ t trace,
      Segment base stop s [observe (.bl LocalCall.now.displacement) s] child ∧
      Returned .macos (LocalCall.now.target base) api (LocalCall.now.link base) c child trace t ∧
      (∀ obs ∈ trace, Granted .macos api child obs) ∧ trace.length ≤ 19 ∧
      t.pc = LocalCall.now.link base ∧ t.sp = s.sp ∧ t.readReg64 .x0 = result .macos c.value ∧
      OutsideFrame child t .macos ∧ ABI child t := by
  let child := (linkedProgram base).evalInst (.bl LocalCall.now.displacement) s
  obtain ⟨wrapper, childPC, childLink, childSP, _, _, _, _⟩ := local_call .now base stop s pc live away image
  have linkedPC : child.pc = LocalCall.now.target base := childPC
  have linkedReturn : continuation child = LocalCall.now.link base := childLink
  let checked := _root_.ARM64.MacOS.discv5_shell_now.equal
  obtain ⟨t, trace, completion, bound, _⟩ := checked.termination api c child entry
  have resultEq := checked.reference api c child t trace entry completion
  have abi := checked.abi api c child t trace entry completion
  have safety := checked.memorySafety api c child t trace entry completion
  have reached : t.pc = LocalCall.now.link base := abi.1.trans linkedReturn
  have body : Returned .macos (LocalCall.now.target base) api (LocalCall.now.link base) c child trace t := by
    simpa only [linkedPC, linkedReturn] using completion
  exact ⟨t, trace, wrapper, body, safety.1, bound, reached, abi.2.2.1.trans childSP, resultEq, safety.2, abi⟩

end Now

namespace Sender
set_option maxRecDepth 4096
open Discv5.ShellEndpoint.ARM64

theorem actual_call (base stop : Address) (s : State)
    (pc : s.pc = Discv5.ShellNow.ARM64.System.sitePC base LocalCall.endpoint.slot.val)
    (live : s.status = .Running) (away : s.pc ≠ stop)
    (image : Loaded Linked.words base s.mem)
    (entry : Entry .macos ((linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement) s)) :
    let child := (linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement) s
    ∃ t trace,
      Segment base stop s [observe (.bl LocalCall.endpoint.displacement) s] child ∧
      Completed .macos (LocalCall.endpoint.target base) (LocalCall.endpoint.link base) child trace t ∧
      (∀ obs ∈ trace, Granted child obs) ∧ trace.length ≤ 26 ∧
      t.pc = LocalCall.endpoint.link base ∧ t.sp = s.sp ∧ Result .macos child t ∧ Frame child t ∧ Preserved child t := by
  let child := (linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement) s
  obtain ⟨wrapper, childPC, childLink, childSP, _, _, _, _⟩ := local_call .endpoint base stop s pc live away image
  have linkedPC : child.pc = LocalCall.endpoint.target base := childPC
  have linkedReturn : continuation child = LocalCall.endpoint.link base := childLink
  let checked := _root_.ARM64.MacOS.discv5_shell_endpoint.equal
  obtain ⟨t, trace, completion, bound, _⟩ := checked.termination child entry
  have resultEq := checked.reference child t trace entry completion
  have abi := checked.abi child t trace entry completion
  have safety := checked.memorySafety child t trace entry completion
  have reached : t.pc = LocalCall.endpoint.link base := abi.2.1.trans linkedReturn
  have body : Completed .macos (LocalCall.endpoint.target base) (LocalCall.endpoint.link base) child trace t := by
    simpa only [linkedPC, linkedReturn] using completion
  exact ⟨t, trace, wrapper, body, safety.1, bound, reached, abi.2.2.1.trans childSP, resultEq, safety.2, abi⟩

end Sender

end Discv5.ShellReceive.MacOS.ARM64
