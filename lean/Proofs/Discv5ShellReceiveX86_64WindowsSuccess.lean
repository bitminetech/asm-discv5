import Proofs.Discv5ShellReceiveX86_64WindowsFinish
import Proofs.Discv5ShellReceiveX86_64WindowsPayload

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.X86_64.Windows (Completion homeWrites_frame)
open Discv5.ShellEndpoint.X86_64 (fields fields_agree input output readEndpoint)
open Discv5.ShellReceive.X86_64.Linux (zeroBytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem execute_transfer {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (saved : SavedRegisters owner s) (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (pc : s.rip = owner.rip + 121#64) (contextPtr : s.regs.rbx = (context owner).base)
    (eventPtr : s.regs.r12 = (event owner).base) (direction : s.flags.df = false)
    (registers : Completion) (c : ReceiveCompletion socket) (d : Datagram)
    (transferred : c.reply = .transferred d)
    (sender : receiveSenderValid (receiveAPIState api owner s) c) :
    let call := receiveAPIState api owner s
    let expected := Discv5.ShellEndpoint.reference d.sender
    let length := BitVec.ofNat 64 d.bytes.length
    let transport := nativeReturn registers c.status (receiveMemory c call) call
    ∃ out trace endpoint,
      Replay g api owner socket s none trace [.receive (receiveCall call) c registers] out none ∧
      (receiveCall call).arguments socket ∧ trace.length ≤ 76 ∧ Returned owner out ∧
      readEndpoint endpoint ((event owner).base + 16) = expected.2 ∧
      (∀ i < packetCapacity,
        endpoint.read ((event owner).base + 56 + BitVec.ofNat 64 i) =
          transport.mem.read ((event owner).base + 56 + BitVec.ofNat 64 i)) ∧
      (∀ (i : Nat) (hi : i < d.bytes.length),
        endpoint.read ((event owner).base + 56 + BitVec.ofNat 64 i) = (d.bytes[i]'hi).toBitVec) ∧
      (if expected.1 = 0 then
        out.mem = idleMemory endpoint (event owner).base 10047 ∧
        out.mem.readSize .q (event owner).base = 24 ∧ out.mem.readSize .q ((event owner).base + 8) = 8 ∧
        out.mem.readSize .q ((event owner).base + 16) = 10047
      else
        out.mem = zeroBytes (packetMemory endpoint (event owner).base length)
          ((event owner).base + BitVec.ofNat 64 (56 + d.bytes.length)) (tailPadding d.bytes.length)) := by
  let call := receiveAPIState api owner s
  let next := nativeReturn registers c.status (receiveMemory c call) call
  have cap : d.bytes.length ≤ packetCapacity := by
    have valid := c.valid
    rw [transferred] at valid
    exact valid rfl
  have statusWord : c.status = BitVec.ofNat 32 d.bytes.length := by
    simp [ReceiveCompletion.status, transferred]
  have length32 : (BitVec.ofNat 32 d.bytes.length).toNat = d.bytes.length :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap (by decide))
  have notFailed : c.status ≠ -1 := by
    intro eq
    have bad := congrArg BitVec.toNat (statusWord.symm.trans eq)
    rw [length32] at bad
    change d.bytes.length = 4294967295 at bad
    rw [bad] at cap
    exact (by decide : ¬(4294967295 ≤ packetCapacity)) cap
  have success : c.lastError = none := by simp [ReceiveCompletion.lastError, transferred]
  obtain ⟨_, recv, args, recvLen, nextLive, nextPC, nextSP, status, nextFrame, nextSaved, nextOutput⟩ :=
    receive_native_return entry stable live sp contextPtr pc eventPtr saved registers c sender
  obtain ⟨t, _, dispatch, tPC, dispatchLen, tLive, tMem, tSP, tOutput, size, tDF⟩ :=
    dispatch_receive (s := next) entry nextFrame nextLive nextPC c status
  rw [if_neg notFailed] at tPC dispatchLen
  have tSaved : SavedRegisters owner t := by simpa only [SavedRegisters, tMem] using nextSaved
  have nextDF : next.flags.df = false :=
    (receive_direction api owner s live registers c.status (receiveMemory c call)).trans direction
  obtain ⟨_, _, _, _, _, callSP, _, _, home, _, _, _, _, _, _, _, _, _⟩ :=
    receive_enter entry stable live sp contextPtr pc
  obtain ⟨_, _, payloadAddr, senderAddr, lengthAddr⟩ := receive_arguments entry stable live sp contextPtr pc eventPtr
  let child := endpointChild owner t
  obtain ⟨normalized, _, normalize, normalizeLen, normalFrame, normalSaved, normalLive, normalSP,
    normalPC, normalOutput, sameSize, normalDF, result, inputPtr, target, callKept, childKept⟩ :=
      endpoint_call entry (frame_with_same_mem nextFrame tMem) tLive (tSP.trans nextSP) tSaved tPC
        (tOutput.trans nextOutput)
  let senderState := {call with
    mem := receiveMemory c call,
    regs := {call.regs with rdi := (receiveCall call).sender}}
  have source : input child = input senderState := inputPtr.trans senderAddr.symm
  have fieldEq : fields .windows child = fields .windows senderState := by
    apply fields_agree source
    intro i hi
    change child.mem.read (child.regs.rdi + BitVec.ofNat 64 i) =
      (receiveMemory c call).read ((receiveCall call).sender + BitVec.ofNat 64 i)
    rw [inputPtr, senderAddr]
    have outsideLink := local_above_link entry (by omega : 48+i < 248)
    have unchanged : child.mem.read (localBase owner + BitVec.ofNat 64 48 + BitVec.ofNat 64 i) =
        t.mem.read (localBase owner + BitVec.ofNat 64 48 + BitVec.ofNat 64 i) := callKept _ outsideLink
    change child.mem.read (localBase owner + BitVec.ofNat 64 48 + BitVec.ofNat 64 i) = _
    rw [unchanged, tMem]
    change (registers.writeHome call.regs.rsp (receiveMemory c call)).read
      (localBase owner + 48 + BitVec.ofNat 64 i) = _
    apply homeWrites_frame
    intro j eq
    change localBase owner + BitVec.ofNat 64 48 + BitVec.ofNat 64 i =
      call.regs.rsp + 8#64 + BitVec.ofNat 64 j.val at eq
    rw [callSP, BitVec.sub_add_cancel, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    have raw := congrArg BitVec.toNat ((BitVec.add_right_inj (localBase owner)).mp eq)
    have jSmall := j.isLt
    simp only [BitVec.toNat_ofNat] at raw
    rw [Nat.mod_eq_of_lt (by omega : 48+i < 2^64), Nat.mod_eq_of_lt (by omega : j.val < 2^64)] at raw
    omega
  have endpointSpec : Discv5.ShellEndpoint.reference (fields .windows child) =
      Discv5.ShellEndpoint.reference d.sender := by
    rw [fieldEq]
    unfold receiveSenderValid at sender
    rwa [transferred] at sender
  change normalized.regs.rax = _ ∧ readEndpoint normalized.mem (output child) = _ at result
  rw [endpointSpec] at result
  change output child = (event owner).base + 16 at target
  rw [target] at result
  have actualSize : normalized.regs.r14 = BitVec.ofNat 64 d.bytes.length := by
    rw [sameSize, size notFailed, statusWord]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), length32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap (by decide))]
  have length64 : (BitVec.ofNat 64 d.bytes.length).toNat = d.bytes.length :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap (by decide))
  have normalCap : normalized.regs.r14.toNat ≤ packetCapacity := by rwa [actualSize, length64]
  obtain ⟨out, _, finish, finishLen, returned, eventResult⟩ :=
    finish_endpoint entry normalFrame normalLive normalSP normalSaved normalPC normalOutput
      (normalDF.trans (tDF.trans nextDF)) normalCap
  rw [result.1, actualSize] at eventResult
  have packed : BitVec.ofNat 64 d.bytes.length + 56 = BitVec.ofNat 64 (56 + d.bytes.length) := by
    change BitVec.ofNat 64 d.bytes.length + BitVec.ofNat 64 56 = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  simp only [length64, packed] at eventResult
  have payloadKept (i : Nat) (hi : i < packetCapacity) :
      normalized.mem.read ((event owner).base + 56 + BitVec.ofNat 64 i) =
        next.mem.read ((event owner).base + 56 + BitVec.ofNat 64 i) := by
    let p := (event owner).base + BitVec.ofNat 64 56 + BitVec.ofNat 64 i
    have inside := event_contains entry 56 packetCapacity (by decide) hi
    have away : ¬(⟨(event owner).base + 16, 32⟩ : Region).Contains p := by
      have outer := entry.eventEnd
      change (event owner).base.toNat + 1336 < 2^64 at outer
      change i < 1280 at hi
      intro hit
      have within := hit.2
      change p.toNat < ((event owner).base + 16#64).toNat + 32 at within
      dsimp only [p] at within
      simp only [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_ofNat] at within
      change ((event owner).base.toNat + ((56 + i % 2^64) % 2^64)) % 2^64 <
        ((event owner).base.toNat + 16) % 2^64 + 32 at within
      rw [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : 56+i < 2^64),
        Nat.mod_eq_of_lt (by omega : (event owner).base.toNat + (56+i) < 2^64),
        Nat.mod_eq_of_lt (by omega : (event owner).base.toNat + 16 < 2^64)] at within
      omega
    have linkAway : ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains p := by
      intro hit
      have stackSpan : (⟨localBase owner - 8#64, 8⟩ : Region) =
          ⟨(stack owner).base + BitVec.ofNat 64 48, 8⟩ := by
        congr 1
        change owner.regs.rsp - 248#64 - 8#64 = owner.regs.rsp - 304#64 + 48#64
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      rw [stackSpan] at hit
      exact entry.separate _ ((input_region entry 48 8 (by decide) (by decide)).2 _ hit) inside
    exact (childKept p away).trans ((callKept p linkAway).trans (congrArg (fun m : Mem => m.read p) tMem))
  have payload (i : Nat) (hi : i < d.bytes.length) :
      normalized.mem.read ((event owner).base + 56 + BitVec.ofNat 64 i) = d.bytes[i].toBitVec :=
    (payloadKept i (Nat.lt_of_lt_of_le hi cap)).trans
      (received_payload entry c d transferred registers callSP payloadAddr senderAddr lengthAddr i hi)
  have ready := recv.append dispatch
  rw [success] at ready
  exact ⟨out, _, normalized.mem, (ready.append normalize).append finish, args,
    by simp only [List.length_append, recvLen, dispatchLen]; omega, returned, result.2, payloadKept, payload, eventResult⟩

theorem execute_receive_success {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first pollRegisters : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) :
    ∃ pollArgs call, pollArgs.arguments socket (firstInterval deadline first) ∧
      (∃ pre, Replay g api owner socket owner none pre
      [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters] call none ∧ call.rip = api.receive) ∧
      ∀ (registers : Completion) (c : ReceiveCompletion socket) (d : Datagram),
      c.reply = .transferred d → receiveSenderValid call c →
      let expected := Discv5.ShellEndpoint.reference d.sender
      let length := BitVec.ofNat 64 d.bytes.length
      let transport := nativeReturn registers c.status (receiveMemory c call) call
      ∃ out trace endpoint,
        Replay g api owner socket owner none trace
          [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters,
            .receive (receiveCall call) c registers] out none ∧
        (receiveCall call).arguments socket ∧ trace.length ≤ 120 ∧ Returned owner out ∧
        readEndpoint endpoint ((event owner).base + 16) = expected.2 ∧
        (∀ i < packetCapacity,
          endpoint.read ((event owner).base + 56 + BitVec.ofNat 64 i) =
            transport.mem.read ((event owner).base + 56 + BitVec.ofNat 64 i)) ∧
        (∀ (i : Nat) (hi : i < d.bytes.length),
          endpoint.read ((event owner).base + 56 + BitVec.ofNat 64 i) = (d.bytes[i]'hi).toBitVec) ∧
        (if expected.1 = 0 then
          out.mem = idleMemory endpoint (event owner).base 10047 ∧
          out.mem.readSize .q (event owner).base = 24 ∧ out.mem.readSize .q ((event owner).base + 8) = 8 ∧
          out.mem.readSize .q ((event owner).base + 16) = 10047
        else
          out.mem = zeroBytes (packetMemory endpoint (event owner).base length)
            ((event owner).base + BitVec.ofNat 64 (56 + d.bytes.length)) (tailPadding d.bytes.length)) := by
  obtain ⟨s, _, pollArgs, arrived, polls, arriveLen, frame, saved, live, sp, pc, src, eventPtr, direction⟩ :=
    reaches_receive entry first pollRegisters flags nonzero
  obtain ⟨_, enter, _, _, atAPI, _⟩ := receive_enter entry frame live sp src pc
  refine ⟨pollArgs, receiveAPIState api owner s, polls, ⟨_, arrived.append enter, atAPI⟩, ?_⟩
  intro registers c d transferred sender
  obtain ⟨out, _, endpoint, delivery, arguments, deliveryLen, returned, decoded, kept, payload, eventResult⟩ :=
    execute_transfer entry frame saved live sp pc src eventPtr direction registers c d transferred sender
  exact ⟨out, _, endpoint, arrived.append delivery, arguments, by simp only [List.length_append]; omega,
    returned, decoded, kept, payload, eventResult⟩

end Discv5.ShellReceive.X86_64.Windows
