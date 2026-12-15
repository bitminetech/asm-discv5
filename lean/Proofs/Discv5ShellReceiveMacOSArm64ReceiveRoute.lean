import Proofs.Discv5ShellReceiveMacOSArm64ReceiveArgs
import Proofs.Discv5ShellReceiveMacOSArm64Sender

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

def receiveSign : Instr := .tbz .W64 true .x0 63 80

def senderArguments : List Instr :=
  [.logicalShift .W64 .ORR (.gpr 22) .xzr .x0 .LSL 0,
   .addSubImm .W64 .ADD .x0 .sp 64 false,
   .addSubImm .W64 .ADD .x1 (.gpr 21) 16 false]

def senderStatus : List Instr :=
  [.moveWide .W64 .MOVZ (.gpr 9) 47 0, .cbz .W64 false .x0 68]

theorem route_image :
    ((Linked.words.drop (756 / 4)).take 4).map decode =
      (receiveSign :: senderArguments).map some ∧
    ((Linked.words.drop (776 / 4)).take 2).map decode = senderStatus.map some := by
  decide +kernel

theorem receive_sign_execution (base : Address) (s : State) :
    (linkedProgram base).evalInst receiveSign s =
      if (s.readReg64 .x0).getLsbD 63 then s.setPC (s.pc + 80) else s.advancePC := by
  simp [receiveSign, Program.evalInst, execInstWithSvc]

theorem sender_arguments_execution (base : Address) (s : State) :
    let t := senderArguments.foldl (fun t ins => (linkedProgram base).evalInst ins t) s
    t.pc = s.pc + 12 ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 .x0 = s.sp + 64 ∧ t.readReg64 .x1 = s.readReg64 (.gpr 21) + 16 ∧
      t.readReg64 (.gpr 22) = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := by
  simp only [senderArguments, List.foldl_cons, List.foldl_nil]
  have move : (linkedProgram base).evalInst
      (.logicalShift .W64 .ORR (.gpr 22) .xzr .x0 .LSL 0) s =
        (s.writeReg64 (.gpr 22) (s.readReg64 .x0)).advancePC :=
    Discv5.Action.ARM64.move_gpr base s (.gpr 22) .x0
  have add (t : State) (dst src : Reg) (imm : BitVec 12) :
      (linkedProgram base).evalInst (.addSubImm .W64 .ADD dst src imm false) t =
        (t.writeReg64 dst (t.readReg64 src + imm.zeroExtend 64)).advancePC :=
    addImmediate base t dst src imm
  rw [move, add, add]
  simp [State.advancePC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.reduceAdd]
  all_goals rfl

theorem sender_status_execution (base : Address) (s : State) :
    let t := senderStatus.foldl (fun t ins => (linkedProgram base).evalInst ins t) s
    t.pc = (if s.readReg64 .x0 = 0 then s.pc + 72 else s.pc + 8) ∧
      t.mem = s.mem ∧ t.readReg64 (.gpr 9) = 47 := by
  simp only [senderStatus, List.foldl_cons, List.foldl_nil]
  change (let moved := (s.writeReg64 (.gpr 9) 47).advancePC
          let t := (linkedProgram base).evalInst (.cbz .W64 false .x0 68) moved
          _)
  simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
    State.readReg64, State.writeReg64, State.readReg, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.reduceAdd]
  split <;> simp_all


open Discv5.ShellReceive (ReceiveRequest Datagram)
open Discv5.ShellReceive.MacOS.X86_64 (NativeReceive)

theorem receive_transfer_sign {req : ReceiveRequest} (reply : NativeReceive req)
    (packet : Datagram) (transferred : reply.reply = .transferred packet)
    (capacity : req.capacity = 1280) :
    reply.value.getLsbD 63 = false := by
  unfold NativeReceive.value
  rw [transferred, capacity]
  change (min 1280 packet.bytes.length % 2^64).testBit 63 = false
  have bound : min 1280 packet.bytes.length ≤ 1280 := Nat.min_le_left ..
  apply Nat.testBit_lt_two_pow
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem receive_error_sign {req : ReceiveRequest} (reply : NativeReceive req)
    (errno : UInt32) {writes} (failed : reply.reply = .failed errno writes) :
    reply.value.getLsbD 63 = true := by
  unfold NativeReceive.value
  rw [failed]
  change (-1 : BitVec 64).getLsbD 63 = true
  decide +kernel

open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe)

def receiveSignSlot : Slot := ⟨189, by rw [Linked.length]; decide⟩

theorem receive_sign_step {base stop : Address} {s : State} (image : Loaded Linked.words base s.mem)
    (running : s.status = .Running) (away : s.pc ≠ stop)
    (pc : s.pc = sitePC base receiveSignSlot.val) :
    Segment base stop s [observe receiveSign s]
      (if (s.readReg64 .x0).getLsbD 63 then s.setPC (s.pc + 80) else s.advancePC) := by
  rw [← receive_sign_execution base s]
  exact linked_step image running away receiveSignSlot pc (by decide +kernel)

def senderArgSlot (i : Fin 3) : Slot := ⟨190 + i.val, by
  rw [Linked.length]
  have := i.isLt
  omega⟩

theorem sender_arg_decode (i : Fin 3) :
    decode Linked.words[(senderArgSlot i).val] = some (senderArguments[i.val]'(by exact i.isLt)) := by
  obtain ⟨n, hn⟩ := i
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel +revert

theorem sender_argument_segment {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 190)
    (away : ∀ i : Fin 3, sitePC base (senderArgSlot i).val ≠ stop) :
    ∃ trace, trace.length = 3 ∧
      Segment base stop s trace
        (senderArguments.foldl (fun t ins => (linkedProgram base).evalInst ins t) s) := by
  let p := linkedProgram base
  let s₁ := p.evalInst senderArguments[0] s
  let s₂ := p.evalInst senderArguments[1] s₁
  have a₁ : s₁ = (s.writeReg64 (.gpr 22) (s.readReg64 .x0)).advancePC :=
    Discv5.Action.ARM64.move_gpr base s (.gpr 22) .x0
  have a₂ : s₂ = (s₁.writeReg64 .x0 (s₁.sp + 64)).advancePC :=
    addImmediate base s₁ .x0 .sp 64
  have pc₁ : s₁.pc = sitePC base (senderArgSlot 1).val := by
    rw [a₁]
    change s.pc + 4 = _
    rw [pc]
    simp [senderArgSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have pc₂ : s₂.pc = sitePC base (senderArgSlot 2).val := by
    rw [a₂]
    change s₁.pc + 4 = _
    rw [pc₁]
    simp [senderArgSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have b₁ : s₁.mem = s.mem := by rw [a₁]; rfl
  have b₂ : s₂.mem = s.mem := by rw [a₂]; exact b₁
  have r₁ : s₁.status = .Running := by rw [a₁]; exact running
  have r₂ : s₂.status = .Running := by rw [a₂]; exact r₁
  have first := linked_step image running (pc ▸ away 0) (senderArgSlot 0) pc
    (sender_arg_decode 0)
  have second := linked_step (s := s₁) (b₁ ▸ image : Loaded Linked.words base s₁.mem) r₁
    (pc₁ ▸ away 1) (senderArgSlot 1) pc₁ (sender_arg_decode 1)
  have third := linked_step (s := s₂) (b₂ ▸ image : Loaded Linked.words base s₂.mem) r₂
    (pc₂ ▸ away 2) (senderArgSlot 2) pc₂ (sender_arg_decode 2)
  exact ⟨_, rfl, (first.append second).append third⟩

def senderCallState (base : Address) (s : State) : State :=
  senderArguments.foldl (fun t ins => (linkedProgram base).evalInst ins t) s.advancePC

theorem sender_call_state (base : Address) (s : State)
    (pc : s.pc = sitePC base receiveSignSlot.val) :
    let args := senderCallState base s
    args.pc = sitePC base LocalCall.endpoint.slot.val ∧ args.mem = s.mem ∧
      args.status = s.status ∧ args.sp = s.sp ∧ args.readReg64 .x0 = s.sp + 64 ∧
      args.readReg64 .x1 = s.readReg64 (.gpr 21) + 16 ∧ args.readReg64 (.gpr 22) = s.readReg64 .x0 ∧
      args.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := by
  have ⟨atCall, rest⟩ := sender_arguments_execution base s.advancePC
  refine ⟨?_, rest⟩
  change (senderCallState base s).pc = _
  rw [show (senderCallState base s).pc = s.advancePC.pc + 12 from atCall]
  change s.pc + 4#64 + 12#64 = _
  rw [pc]
  simp [receiveSignSlot, LocalCall.slot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]

theorem sender_call_segment {base stop : Address} {req : ReceiveRequest} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (branchAway : s.pc ≠ stop) (pc : s.pc = sitePC base receiveSignSlot.val)
    (argsAway : ∀ i : Fin 3, sitePC base (senderArgSlot i).val ≠ stop)
    (reply : NativeReceive req) (packet : Datagram) (transferred : reply.reply = .transferred packet)
    (capacity : req.capacity = 1280) (nativeValue : s.readReg64 .x0 = reply.value) :
    ∃ trace, trace.length = 4 ∧ Segment base stop s trace (senderCallState base s) := by
  have first := receive_sign_step image running branchAway pc
  rw [nativeValue, receive_transfer_sign reply packet transferred capacity] at first
  simp only [Bool.false_eq_true, if_false] at first
  have nextPC : s.advancePC.pc = sitePC base 190 := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [receiveSignSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨trace, count, tail⟩ := sender_argument_segment (s := s.advancePC) image running nextPC argsAway
  refine ⟨_, ?_, first.append tail⟩
  rw [List.length_append, count]
  rfl

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.ARM64 (Entry Completed Granted Frame Preserved readEndpoint input output)

theorem transferred_endpoint_segment {base stop : Address} {req : ReceiveRequest}
    {process : ProcessView} {nativeState s : State} {reply : NativeReceive req}
    (sender : SenderReceipt process nativeState reply) (packet : Datagram)
    (transferred : reply.reply = .transferred packet) (capacity : req.capacity = 1280)
    (nativeValue : s.readReg64 .x0 = reply.value)
    (nativeMemory : s.mem = (receiveReturn process nativeState reply).memory)
    (senderPointer : s.sp + 64 = nativeState.readReg64 (.gpr 4))
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base receiveSignSlot.val) (away : s.pc ≠ stop)
    (argsAway : ∀ i : Fin 3, sitePC base (senderArgSlot i).val ≠ stop)
    (childAway : sitePC base LocalCall.endpoint.slot.val ≠ stop)
    (entry : Entry .macos ((linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement)
      (senderCallState base s))) :
    let call := senderCallState base s
    let child := (linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement) call
    ∃ t front suffix,
      Segment base stop s front child ∧ front.length = 5 ∧
      Completed .macos (LocalCall.endpoint.target base) (LocalCall.endpoint.link base) child suffix t ∧
      (∀ obs ∈ suffix, Granted child obs) ∧ suffix.length ≤ 26 ∧
      t.pc = LocalCall.endpoint.link base ∧ t.sp = s.sp ∧
      t.readReg64 .x0 = (reference packet.sender).1 ∧
      readEndpoint t.mem (s.readReg64 (.gpr 21) + 16) = (reference packet.sender).2 ∧ Frame child t ∧ Preserved child t ∧
      t.readReg64 (.gpr 22) = reply.value ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := by
  let call := senderCallState base s
  obtain ⟨callPC, callMemory, callStatus, callSP, arg₀, arg₁, length, event⟩ := sender_call_state base s pc
  obtain ⟨front, count, prep⟩ :=
    sender_call_segment image running away pc argsAway reply packet transferred capacity nativeValue
  have stable : call.mem = (receiveReturn process nativeState reply).memory :=
    callMemory.trans nativeMemory
  obtain ⟨t, suffix, step, child, grants, bound, continued, stack, status, address, frame, preserved⟩ :=
    actual_received_sender sender packet transferred base stop call callPC
      (callStatus.trans running) (callPC ▸ childAway) (callMemory ▸ image) entry
      (arg₀.trans senderPointer) (fun _ _ => by rw [stable])
  refine ⟨t, _, suffix, prep.append step, ?_, child, grants, bound, continued,
    stack.trans callSP, status, ?_, frame, preserved, ?_, ?_⟩
  · rw [List.length_append, count]
    rfl
  · exact (congrArg (readEndpoint t.mem) arg₁.symm).trans address
  · exact (preserved.2.2.2 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (length.trans nativeValue)
  · exact (preserved.2.2.2 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans event

def senderStatusSlot (i : Fin 2) : Slot := ⟨194 + i.val, by
  rw [Linked.length]
  have := i.isLt
  omega⟩

theorem sender_status_segment {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 194)
    (away : ∀ i : Fin 2, sitePC base (senderStatusSlot i).val ≠ stop) :
    ∃ trace, trace.length = 2 ∧ (∀ o ∈ trace, o.read = none ∧ o.write = none) ∧
      Segment base stop s trace
        (senderStatus.foldl (fun t ins => (linkedProgram base).evalInst ins t) s) := by
  let mid := (s.writeReg64 (.gpr 9) 47).advancePC
  have pc₂ : mid.pc = sitePC base (senderStatusSlot 1).val := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [senderStatusSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have first := linked_step (s := s) image running (pc ▸ away 0) (senderStatusSlot 0) pc
    (by decide +kernel : decode Linked.words[(senderStatusSlot 0).val] = some senderStatus[0])
  have second := linked_step (s := mid) image running (pc₂ ▸ away 1) (senderStatusSlot 1) pc₂
    (by decide +kernel : decode Linked.words[(senderStatusSlot 1).val] = some senderStatus[1])
  refine ⟨_, rfl, ?_, first.append second⟩
  intro o ho
  simp only [List.mem_append,List.mem_singleton] at ho
  rcases ho with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem endpoint_continuation_is_sender_status (base : Address) :
    LocalCall.endpoint.link base = sitePC base 194 := by
  simp [LocalCall.link, LocalCall.slot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]

theorem endpoint_status_not_clobbered (base : Address) (s : State) :
    let t := senderStatus.foldl (fun t ins => (linkedProgram base).evalInst ins t) s
    t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.status = s.status ∧ t.sp = s.sp := by
  simp only [senderStatus, List.foldl_cons, List.foldl_nil]
  change (let moved := (s.writeReg64 (.gpr 9) 47).advancePC
          let t := (linkedProgram base).evalInst (.cbz .W64 false .x0 68) moved
          _)
  simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
    State.readReg64, State.writeReg64, State.readReg, State.writeReg, RegFile.read, RegFile.write]
  all_goals split <;> simp [BitVec.reduceEq]

open Discv5.ShellEndpoint.ARM64 (ImageLoaded continuation)
open Discv5.ShellSockaddr.ARM64 (Within)

structure SenderLoans (base : Address) (s : State) : Prop where
  image : ImageLoaded .macos (LocalCall.endpoint.target base) s.mem
  code : Region.Valid ⟨LocalCall.endpoint.target base, 136⟩
  source : Region.Valid ⟨s.sp + 64, 24⟩
  destination : Region.Valid ⟨s.readReg64 (.gpr 21) + 16, 32⟩
  readable : s.mem.canRead (s.sp + 64) 24 = true
  writable : s.mem.canWrite (s.readReg64 (.gpr 21) + 16) 32 = true
  inputApart : ∀ a, Within (s.sp + 64) 24 a → ¬ Within (s.readReg64 (.gpr 21) + 16) 32 a
  codeApart : ∀ a, Within (LocalCall.endpoint.target base) 136 a →
    ¬ Within (s.readReg64 (.gpr 21) + 16) 32 a
  linkOutside : ¬ Within (LocalCall.endpoint.target base) 136 (LocalCall.endpoint.link base)
  linkAligned : (LocalCall.endpoint.link base).toNat % 4 = 0
  linkExecutable : s.mem.canExec (LocalCall.endpoint.link base) 4 = true
  stackAligned : s.sp.toNat % 16 = 0

theorem sender_entry {base stop : Address} {s : State} (loans : SenderLoans base s)
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base receiveSignSlot.val)
    (away : sitePC base LocalCall.endpoint.slot.val ≠ stop) :
    Entry .macos ((linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement)
      (senderCallState base s)) := by
  let call := senderCallState base s
  obtain ⟨callPC, callMemory, callStatus, callSP, arg₀, arg₁, _, _⟩ := sender_call_state base s pc
  obtain ⟨_, codePC, link, sp, mem, status, x₀, x₁⟩ :=
    local_call .endpoint base stop call callPC (callStatus.trans running) (callPC ▸ away)
      (callMemory ▸ image)
  let child := (linkedProgram base).evalInst (.bl LocalCall.endpoint.displacement) call
  have memory : child.mem = s.mem := mem.trans callMemory
  have source : input child = s.sp + 64 := x₀.trans arg₀
  have destination : output child = s.readReg64 (.gpr 21) + 16 := x₁.trans arg₁
  have stack : child.sp = s.sp := sp.trans callSP
  have continued : continuation child = LocalCall.endpoint.link base := link
  constructor
  · change ImageLoaded .macos child.pc child.mem
    rw [codePC, memory]; exact loans.image
  · exact status.trans (callStatus.trans running)
  · change Region.Valid ⟨child.pc, 136⟩
    rw [codePC]; exact loans.code
  · rw [source]; exact loans.source
  · rw [destination]; exact loans.destination
  · rw [memory, source]; exact loans.readable
  · rw [memory, destination]; exact loans.writable
  · rw [source, destination]; exact loans.inputApart
  · change ∀ a, Within child.pc 136 a → ¬ Within (output child) 32 a
    rw [codePC, destination]; exact loans.codeApart
  · change ¬ Within child.pc 136 (continuation child)
    rw [codePC, continued]; exact loans.linkOutside
  · rw [continued]; exact loans.linkAligned
  · rw [memory, continued]; exact loans.linkExecutable
  · change child.sp.toNat % 16 = 0
    rw [stack]; exact loans.stackAligned

end Discv5.ShellReceive.MacOS.ARM64
