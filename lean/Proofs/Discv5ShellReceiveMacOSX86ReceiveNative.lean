import Proofs.Discv5ShellReceiveMacOSX86Invocation
import Proofs.Discv5ShellReceiveMacOSX86ReceiveRoute
import Proofs.Discv5ShellReceiveMacOSX86ServiceReplies

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive (ReceiveRequest Datagram)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

def receiveImport : Image UInt8 := intelImages[16]

private theorem receiveImport_mem : receiveImport ∈ intelImages :=
  List.getElem_mem (by decide : 16 < intelImages.length)

theorem receiveImport_location : receiveImport.callOffset = 783 ∧ receiveImport.symbol = "_recvfrom" := by
  decide +kernel

def beforeReceiveStub (s : Cpu) : Cpu := step (importedCall receiveImport) s

def atReceive (exports : String → Val) (s : Cpu) : Cpu :=
  (beforeReceiveStub s).setRip (exports receiveImport.symbol)

def completedReceive (exports : String → Val) (process : ProcessView)
    (s : Cpu) (volatile : NativeVolatile) (received : NativeReceive req) : Cpu :=
  resume (atReceive exports s) volatile (receiveReturn process (atReceive exports s) received)

theorem receive_request_at_export {base : Val} (exports : String → Val) (s : Cpu)
    (pc : s.rip = base + 783) (live : s.ms = none)
    (target : canonical (rebaseAddress base receiveImport.trampoline) = true) :
    request .receive (atReceive exports s) = request .receive s := by
  unfold atReceive beforeReceiveStub
  rw [import_execution base receiveImport s live pc target]
  rfl

set_option maxRecDepth 5000 in
theorem receive_native_segment {base stop : Val} {exports : String → Val}
    {s : Cpu} {req : ReceiveRequest}
    (image : loaded s.mem base linkedBody) (mapped : ResolvedImports base exports s.mem)
    (target : canonical (rebaseAddress base receiveImport.trampoline) = true)
    (disjoint : ImportDisjoint base (s.regs.rsp - 8))
    (pc : s.rip = base + 783) (live : s.ms = none) (away : s.rip ≠ stop)
    (process : ProcessView) (volatile : NativeVolatile) (received : NativeReceive req) :
    let api := atReceive exports s
    let resumed := completedReceive exports process s volatile received
    Segment base stop s [observe s (importedCall receiveImport)] (beforeReceiveStub s) ∧
      ImportedExec base receiveImport (beforeReceiveStub s)
        [observe (beforeReceiveStub s) (ripJump (receiveImport.pointerSlot - (receiveImport.trampoline + 6)))]
        api ∧
      api.rip = exports "_recvfrom" ∧ resumed.rip = pcAt base 154 ∧ resumed.regs.rsp = s.regs.rsp ∧
      resumed.ms = none ∧ resumed.regs.rax = received.value ∧
      resumed.mem = (receiveReturn process api received).memory := by
  let receipt := receiveReturn process (atReceive exports s) received
  obtain ⟨service, named, symbol, caller, imported, reached, result, memory, continued⟩ :=
    invocation_resume receiveImport_mem image mapped target disjoint
      (show s.rip = base + BitVec.ofNat 64 receiveImport.callOffset from pc)
      live away volatile receipt.value receipt.memory
  change _ ∧ _ ∧ _ ∧ _
  have atExport : (atReceive exports s).rip = exports "_recvfrom" := by
    unfold atReceive beforeReceiveStub
    rw [reached, symbol, receiveImport_location.2]
  have continuedPC : (completedReceive exports process s volatile received).rip = pcAt base 154 := by
    have next := continued.1
    have width : importLink base receiveImport = pcAt base 154 := by
      unfold importLink pcAt
      have endpoint : receiveImport.callOffset + 5 = offset 154 := by decide +kernel
      change base + BitVec.ofNat 64 receiveImport.callOffset + BitVec.ofNat 64 5 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, endpoint]
    exact next.trans width
  have outerSP : (completedReceive exports process s volatile received).regs.rsp = s.regs.rsp :=
    continued.2
  have resumedLive : (completedReceive exports process s volatile received).ms = none := by
    change (atReceive exports s).ms = none
    unfold atReceive beforeReceiveStub
    rw [import_execution base receiveImport s live pc target]
    exact live
  have value : receipt.value = received.value := by
    cases h : received.reply <;> simp [receipt, receiveReturn, ordinaryReturn, h]
  exact ⟨caller, imported, atExport, continuedPC, outerSP, resumedLive, result.trans value, memory⟩

theorem receive_success_copyout (process : ProcessView) (s : Cpu) (received : NativeReceive req)
    (packet : Datagram) (success : received.reply = .transferred packet) :
    (receiveReturn process s received).memory = received.memory s := by
  simp [receiveReturn, success, ordinaryReturn]

open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.X86_64 (Entry Completed EventGranted Frame Preserved readEndpoint)
open Discv5.Zero.X86_64 (Grants)

set_option maxRecDepth 5000 in
theorem native_transfer_to_endpoint {base stop : Val} {exports : String → Val}
    {s : Cpu} {req : ReceiveRequest} {process : ProcessView} {received : NativeReceive req}
    (volatile : NativeVolatile) (packet : Datagram) (transferred : received.reply = .transferred packet)
    (sender : SenderReceipt (atReceive exports s) received) (capacity : req.capacity = 1280)
    (pointer : s.regs.r8 = s.regs.rsp + 16)
    (image : loaded s.mem base linkedBody) (mapped : ResolvedImports base exports s.mem)
    (target : canonical (rebaseAddress base receiveImport.trampoline) = true)
    (disjoint : ImportDisjoint base (s.regs.rsp - 8))
    (pc : s.rip = base + 783) (live : s.ms = none) (away : s.rip ≠ stop)
    (nextImage : loaded (received.memory (atReceive exports s)) base linkedBody)
    (receiveAway : ∀ i : Slot, 154 ≤ i.val → i.val ≤ 159 → pcAt base i ≠ stop)
    (branchCanonical : canonical (pcAt base 154 + 3 + 2 + 73) = true)
    (childCanonical : canonical (LocalCall.target base .endpoint) = true)
    (g : Grants) (entry : Entry .macos g (step (instruction LocalCall.endpoint.slot)
      (senderCallState (completedReceive exports process s volatile received)))) :
    let resumed := completedReceive exports process s volatile received
    let call := senderCallState resumed
    let child := step (instruction LocalCall.endpoint.slot) call
    ∃ front suffix t,
      Segment base stop s [observe s (importedCall receiveImport)] (beforeReceiveStub s) ∧
      ImportedExec base receiveImport (beforeReceiveStub s)
        [observe (beforeReceiveStub s) (ripJump (receiveImport.pointerSlot - (receiveImport.trampoline + 6)))]
        (atReceive exports s) ∧
      (atReceive exports s).rip = exports "_recvfrom" ∧
      Segment base stop resumed front child ∧ front.length = 6 ∧
      Completed .macos (LocalCall.target base .endpoint) (LocalCall.link base .endpoint) child suffix t ∧
      (∀ obs ∈ suffix, EventGranted .macos g child obs) ∧ suffix.length ≤ 28 ∧
      t.rip = LocalCall.link base .endpoint ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = (reference packet.sender).1 ∧
      readEndpoint t.mem (s.regs.r12 + 16) = (reference packet.sender).2 ∧
      Frame child t.mem ∧ Preserved child t ∧ t.regs.r14 = received.value ∧ t.regs.r12 = s.regs.r12 := by
  obtain ⟨caller, imported, reached, successPC, outerSP, running, value, copyout⟩ :=
    receive_native_segment image mapped target disjoint pc live away process volatile received
  let resumed := completedReceive exports process s volatile received
  have memory : resumed.mem = received.memory (atReceive exports s) :=
    copyout.trans (receive_success_copyout process _ received packet transferred)
  have loaded : loaded resumed.mem base linkedBody := memory.symm ▸ nextImage
  have original (get : Regs → Val)
      (push : ∀ (u : Cpu) (v : Val), get (u.push .q v).regs = get u.regs) :
      get (atReceive exports s).regs = get s.regs := by
    unfold atReceive beforeReceiveStub
    rw [import_execution base receiveImport s live pc target]
    exact push _ _
  have src : resumed.regs.rsp + 16 = (atReceive exports s).regs.r8 :=
    ((congrArg (· + 16) outerSP).trans pointer.symm).trans
      (original Regs.r8 (fun _ _ => rfl)).symm
  have event : resumed.regs.r12 = s.regs.r12 := original Regs.r12 (fun _ _ => rfl)
  obtain ⟨t, front, suffix, preparation, count, child, grants, bound, continued, stack,
    status, address, frame, preserved, length, eventReg⟩ :=
    transferred_endpoint_segment sender packet transferred capacity value memory src loaded running successPC
      receiveAway (successPC ▸ branchCanonical) childCanonical g entry
  exact ⟨front, suffix, t, caller, imported, reached, preparation, count, child, grants, bound,
    continued, stack.trans outerSP, status, (congrArg (fun v => readEndpoint t.mem (v + 16)) event.symm).trans
      address, frame, preserved, length, eventReg.trans event⟩

end Discv5.ShellReceive.MacOS.X86_64
