import Proofs.Discv5ShellReceiveMacOSArm64Invocation
import Proofs.Discv5ShellReceiveMacOSArm64ReceiveRoute

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive.MacOS.Imports (Image armImages)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe)

set_option maxRecDepth 4096 in
def receiveImport : Image (BitVec 32) := armImages[18]

set_option maxRecDepth 4096 in
private theorem receiveImport_mem : receiveImport ∈ armImages := by
  exact List.getElem_mem (by decide : 18 < armImages.length)

theorem receiveImport_location : receiveImport.callOffset = 752 ∧
    receiveImport.symbol = "_recvfrom" ∧ tailImport receiveImport = false := by
  decide +kernel

def beforeReceiveStub (base : Address) (s : State) : State :=
  (linkedProgram base).evalInst (invocationInstruction receiveImport) s

def atReceive (base : Address) (exports : String → Address) (s : State) : State :=
  atPlatform receiveImport exports (beforeReceiveStub base s)

theorem receive_request_at_export (base : Address) (exports : String → Address) (s : State) :
    request (.common .receive) (atReceive base exports s) = request (.common .receive) s := by
  rfl

def completedReceive (base : Address) (exports : String → Address) (process : ProcessView)
    (s : State) (abi : ABICompletion) (received : NativeReceive req) : State :=
  resume (atReceive base exports s) abi (receiveReturn process s received)

set_option maxRecDepth 4096 in
theorem receive_native_segment {base stop : Address} {exports : String → Address}
    {s : State} {req : ReceiveRequest}
    (image : Loaded Linked.words base s.mem)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slideAligned : (base - Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = base + 752) (running : s.status = .Running) (away : s.pc ≠ stop)
    (process : ProcessView) (abi : ABICompletion) (received : NativeReceive req) :
    let resumed := completedReceive base exports process s abi received
    ∃ trace,
      Segment base stop s [observe (invocationInstruction receiveImport) s] (beforeReceiveStub base s) ∧
      ImportedExec base (base - Linked.base) receiveImport (beforeReceiveStub base s) trace
        (atReceive base exports s) ∧ trace.length = 3 ∧
      (atReceive base exports s).pc = exports "_recvfrom" ∧
      resumed.pc = sitePC base receiveSignSlot.val ∧ resumed.sp = s.sp ∧
      resumed.status = .Running ∧ resumed.readReg64 .x0 = received.value ∧
      resumed.mem = (receiveReturn process s received).memory := by
  obtain ⟨trace, service, named, symbol, caller, imported, count, target,
    resumed, stack, live, value, memory⟩ :=
      invocation_resume receiveImport_mem image mapped slideAligned
        (show s.pc = base + BitVec.ofNat 64 receiveImport.callOffset from pc)
        running away {abi with value := received.value} (receiveReturn process s received).memory
  have dest : (atReceive base exports s).pc = exports "_recvfrom" := by
    rw [atReceive, beforeReceiveStub, target, symbol, receiveImport_location.2.1]
  refine ⟨trace, caller, imported, count, dest, ?_, stack, live, value, memory⟩
  change (nativeReturn {abi with value := received.value} (atReceive base exports s)
    (receiveReturn process s received).memory).pc = _
  rw [atReceive, beforeReceiveStub, resumed, pc, receiveImport_location.2.2]
  simp [receiveSignSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]

open Discv5.ShellReceive (Datagram)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.ARM64 (Completed Granted Frame Preserved readEndpoint)

set_option maxRecDepth 4096 in
theorem native_transfer_to_endpoint {base stop : Address} {exports : String → Address}
    {s : State} {req : ReceiveRequest} {process : ProcessView} {received : NativeReceive req}
    (abi : ABICompletion) (packet : Datagram) (transferred : received.reply = .transferred packet)
    (sender : SenderReceipt process s received) (capacity : req.capacity = 1280)
    (pointer : s.readReg64 (.gpr 4) = s.sp + 64)
    (image : Loaded Linked.words base s.mem)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slideAligned : (base - Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = base + 752) (running : s.status = .Running) (away : s.pc ≠ stop)
    (nextImage : Loaded Linked.words base (receiveReturn process s received).memory)
    (signAway : sitePC base receiveSignSlot.val ≠ stop)
    (argsAway : ∀ i : Fin 3, sitePC base (senderArgSlot i).val ≠ stop)
    (childAway : sitePC base LocalCall.endpoint.slot.val ≠ stop)
    (loans : SenderLoans base (completedReceive base exports process s abi received)) :
    let resumed := completedReceive base exports process s abi received
    let call := senderCallState base resumed
    let child := (linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement) call
    ∃ stubTrace front suffix t,
      Segment base stop s [observe (invocationInstruction receiveImport) s] (beforeReceiveStub base s) ∧
      ImportedExec base (base - Linked.base) receiveImport (beforeReceiveStub base s) stubTrace
        (atReceive base exports s) ∧ stubTrace.length = 3 ∧
      (atReceive base exports s).pc = exports "_recvfrom" ∧
      Segment base stop resumed front child ∧ front.length = 5 ∧
      Completed .macos (LocalCall.endpoint.target base) (LocalCall.endpoint.link base) child suffix t ∧
      (∀ obs ∈ suffix, Granted child obs) ∧ suffix.length ≤ 26 ∧
      t.pc = LocalCall.endpoint.link base ∧ t.sp = s.sp ∧
      t.readReg64 .x0 = (reference packet.sender).1 ∧
      readEndpoint t.mem (resumed.readReg64 (.gpr 21) + 16) = (reference packet.sender).2 ∧
      Frame child t ∧ Preserved child t ∧ t.readReg64 (.gpr 22) = received.value ∧
      t.readReg64 (.gpr 21) = resumed.readReg64 (.gpr 21) := by
  obtain ⟨stubTrace, caller, native, stubCount, target, resumedPC, resumedSP, resumedLive,
    resumedValue, resumedMem⟩ :=
    receive_native_segment image mapped slideAligned pc running away process abi received
  let resumed := completedReceive base exports process s abi received
  have loaded : Loaded Linked.words base resumed.mem := resumedMem.symm ▸ nextImage
  have child := sender_entry (stop := stop) loans loaded resumedLive resumedPC childAway
  have senderAddress : resumed.sp + 64 = s.readReg64 (.gpr 4) :=
    (congrArg (· + 64) resumedSP).trans pointer.symm
  obtain ⟨t, front, suffix, preparation, preparations, finished, grants, bound,
    continued, stack, status, address, frame, abiPreserved, length, event⟩ :=
    transferred_endpoint_segment sender packet transferred capacity resumedValue resumedMem senderAddress
      loaded resumedLive resumedPC (resumedPC ▸ signAway) argsAway childAway child
  exact ⟨stubTrace, front, suffix, t, caller, native, stubCount, target, preparation, preparations,
    finished, grants, bound, continued, stack.trans resumedSP, status, address, frame, abiPreserved, length, event⟩

end Discv5.ShellReceive.MacOS.ARM64
