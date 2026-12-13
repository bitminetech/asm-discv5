import Proofs.Discv5ShellReceiveARM64WindowsFinish
import Proofs.Discv5ShellReceiveARM64WindowsPayload

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.ARM64.System (Completion)
open Discv5.ShellEndpoint.ARM64 (fields familyTag family input output readEndpoint)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem execute_transfer {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (saved : SavedRegisters owner s) (live : s.status = .Running) (sp : s.sp = localBase owner)
    (pc : s.pc = pcAt owner.pc ⟨28, by decide⟩)
    (src : s.readReg64 (.gpr 19) = (context owner).base)
    (eventPtr : s.readReg64 (.gpr 21) = (event owner).base)
    (registers : Completion) (c : ReceiveCompletion socket) (d : Datagram)
    (transferred : c.reply = .transferred d)
    (sender : receiveSenderValid (receiveAPIState api socket owner s) c) :
    let call := receiveAPIState api socket owner s
    let expected := Discv5.ShellEndpoint.reference d.sender
    let length := BitVec.ofNat 64 d.bytes.length
    ∃ out trace endpoint,
      Replay api owner socket s none trace [.receive (receiveCall call) c registers] out none ∧
      (receiveCall call).arguments socket ∧ trace.length ≤ 93 ∧ Returned owner out ∧
      readEndpoint endpoint ((event owner).base + 16) = expected.2 ∧
      (∀ a, ¬Discv5.ShellSockaddr.ARM64.Within ((event owner).base + 16) 32 a →
        endpoint.cells a = (receiveMemory c call).cells a) ∧
      (∀ i : Fin d.bytes.length,
        endpoint.read8 ((event owner).base + 56 + BitVec.ofNat 64 i.val) = d.bytes[i].toBitVec) ∧
      (if expected.1 = 0 then
        out.mem = idleMemory endpoint (event owner).base 10047 ∧
        out.mem.read64 (event owner).base = 24 ∧ out.mem.read64 ((event owner).base + 8) = 8 ∧
        out.mem.read64 ((event owner).base + 16) = 10047
      else
        out.mem = zeroBytes (packetMemory endpoint (event owner).base length)
          ((event owner).base + BitVec.ofNat 64 (56 + d.bytes.length)) (tailPadding d.bytes.length)) := by
  let call := receiveAPIState api socket owner s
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
  obtain ⟨_, recv, recvLen, nextLive, nextPC, nextSP, status, nextFrame, nextSaved, nextOutput⟩ :=
    receive_native_return entry stable live sp saved src pc eventPtr registers c sender
  obtain ⟨t, _, dispatch, tPC, dispatchLen, tLive, tSP, tOutput, tMem, size⟩ :=
    dispatch_receive (s := next) entry nextFrame nextLive nextPC c status
  rw [if_neg notFailed] at tPC dispatchLen
  have tFrame := frame_same_memory tMem.symm nextFrame
  have tSaved : SavedRegisters owner t := by simpa only [SavedRegisters, tMem] using nextSaved
  obtain ⟨_, _, _, _, _, _, _, _, args, _, payloadAddr, senderAddr, lengthAddr, _⟩ :=
    receive_enter entry stable live sp src pc eventPtr
  let start := endpointChild owner t
  let normalized := Discv5.ShellEndpoint.ARM64.nativeState .windows start
  obtain ⟨_, normalize, normalizeLen, normalFrame, normalSaved, normalLive, normalSP, normalPC,
      normalOutput, sameSize, result, preserved⟩ :=
    endpoint_call entry tFrame tLive (tSP.trans nextSP) tSaved tPC (tOutput.trans nextOutput)
  let senderState := (call.setMem (receiveMemory c call)).writeReg64 .x0 (receiveCall call).sender
  have senderInput : input start = input senderState := by
    change t.sp = (receiveCall call).sender
    exact (tSP.trans nextSP).trans senderAddr.symm
  have senderMemory : start.mem = senderState.mem := tMem
  have fieldEq : fields .windows start = fields .windows senderState := by
    simp only [fields, familyTag, family, senderInput, senderMemory]; rfl
  have endpointSpec : Discv5.ShellEndpoint.reference (fields .windows start) =
      Discv5.ShellEndpoint.reference d.sender := by
    rw [fieldEq]
    unfold receiveSenderValid at sender
    rwa [transferred] at sender
  change normalized.readReg64 .x0 = _ ∧ readEndpoint normalized.mem (output start) = _ at result
  rw [endpointSpec] at result
  have target : output start = (event owner).base + 16 := by
    change t.readReg64 (.gpr 21) + 16 = _
    rw [tOutput, nextOutput]
  rw [target] at result
  have actualSize : normalized.readReg64 (.gpr 22) = BitVec.ofNat 64 d.bytes.length := by
    rw [sameSize, size notFailed, statusWord]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), length32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap (by decide))]
  have length64 : (BitVec.ofNat 64 d.bytes.length).toNat = d.bytes.length :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap (by decide))
  have normalCap : (normalized.readReg64 (.gpr 22)).toNat ≤ packetCapacity := by
    rwa [actualSize, length64]
  obtain ⟨out, _, finish, finishLen, returned, eventResult⟩ :=
    finish_endpoint entry normalFrame normalLive normalSP normalSaved normalPC normalOutput normalCap
  rw [result.1, actualSize] at eventResult
  simp only [length64] at eventResult
  have payload (i : Fin d.bytes.length) :
      normalized.mem.read8 ((event owner).base + 56 + BitVec.ofNat 64 i.val) = d.bytes[i].toBitVec := by
    let a := (event owner).base + 56 + BitVec.ofNat 64 i.val
    have apart : ¬Discv5.ShellSockaddr.ARM64.Within ((event owner).base + 16) 32 a := by
      rintro ⟨j, fit, eq⟩
      change (event owner).base + BitVec.ofNat 64 56 + BitVec.ofNat 64 i.val =
        (event owner).base + BitVec.ofNat 64 16 + BitVec.ofNat 64 j at eq
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at eq
      have indices := congrArg BitVec.toNat ((BitVec.add_right_inj (event owner).base).mp eq)
      have iFit : i.val < d.bytes.length := i.isLt
      change d.bytes.length ≤ 1280 at cap
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 56+i.val < 2^64),
        Nat.mod_eq_of_lt (by omega : 16+j < 2^64)] at indices
      omega
    have bytes : normalized.mem.cells a = (receiveMemory c call).cells a :=
      (preserved a apart).trans (congrArg (fun m : Memory => m.cells a) tMem)
    change normalized.mem.read8 a = _
    rw [show normalized.mem.read8 a = (receiveMemory c call).read8 a from by unfold Memory.read8; rw [bytes]]
    exact received_payload entry c d transferred payloadAddr senderAddr lengthAddr i
  have ready := recv.append dispatch
  rw [success] at ready
  exact ⟨out, _, normalized.mem, (ready.append normalize).append finish, args,
    by simp only [List.length_append, recvLen, dispatchLen]; omega, returned,
    result.2, fun a apart => (preserved a apart).trans (congrArg (fun m : Memory => m.cells a) tMem),
    payload, eventResult⟩

theorem execute_receive_success {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (first pollRegisters : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) :
    ∃ pollArgs call, pollArgs.arguments socket (firstInterval deadline first) ∧
      (∃ pre, Replay api owner socket owner none pre
      [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters] call none ∧ call.pc = api.receive) ∧
      ∀ (registers : Completion) (c : ReceiveCompletion socket) (d : Datagram),
      c.reply = .transferred d → receiveSenderValid call c →
      let expected := Discv5.ShellEndpoint.reference d.sender
      let length := BitVec.ofNat 64 d.bytes.length
      ∃ out trace endpoint,
        Replay api owner socket owner none trace
          [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters,
            .receive (receiveCall call) c registers] out none ∧
        (receiveCall call).arguments socket ∧ trace.length ≤ 146 ∧ Returned owner out ∧
        readEndpoint endpoint ((event owner).base + 16) = expected.2 ∧
        (∀ a, ¬Discv5.ShellSockaddr.ARM64.Within ((event owner).base + 16) 32 a →
          endpoint.cells a = (receiveMemory c call).cells a) ∧
        (∀ i : Fin d.bytes.length,
          endpoint.read8 ((event owner).base + 56 + BitVec.ofNat 64 i.val) = d.bytes[i].toBitVec) ∧
        (if expected.1 = 0 then
          out.mem = idleMemory endpoint (event owner).base 10047 ∧
          out.mem.read64 (event owner).base = 24 ∧ out.mem.read64 ((event owner).base + 8) = 8 ∧
          out.mem.read64 ((event owner).base + 16) = 10047
        else
          out.mem = zeroBytes (packetMemory endpoint (event owner).base length)
            ((event owner).base + BitVec.ofNat 64 (56 + d.bytes.length)) (tailPadding d.bytes.length)) := by
  obtain ⟨s, _, pollArgs, arrived, polls, arriveLen, frame, saved, live, sp, pc, src, eventPtr⟩ :=
    reaches_receive entry first pollRegisters flags nonzero
  obtain ⟨_, enter, _, _, _, _, atAPI, _⟩ := receive_enter entry frame live sp src pc eventPtr
  refine ⟨pollArgs, receiveAPIState api socket owner s, polls, ⟨_, arrived.append enter, atAPI⟩, ?_⟩
  intro registers c d transferred sender
  obtain ⟨out, _, endpoint, delivery, arguments, deliveryLen, returned, decoded, kept, payload, eventResult⟩ :=
    execute_transfer entry frame saved live sp pc src eventPtr registers c d transferred sender
  exact ⟨out, _, endpoint, arrived.append delivery, arguments, by simp only [List.length_append]; omega,
    returned, decoded, kept, payload, eventResult⟩

end Discv5.ShellReceive.ARM64.Windows
