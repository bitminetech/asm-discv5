import Proofs.Discv5ShellSendX86_64WindowsReach
import Proofs.Discv5ShellSendX86_64WindowsLastError

namespace Discv5.ShellSend.X86_64.Windows

open X86

set_option maxRecDepth 5000
set_option maxHeartbeats 800000

def observedSend (api : APIs) (s : Cpu) (socket : Socket) (endpoint : Discv5.ShellSockaddr.UDPEndpoint)
    (payload : List UInt8) : List Observation :=
  sendPrefixTrace s ++ [.send api.sendto (issuedArguments s socket endpoint payload)
    (s.regs.rsp - 240) (api.sendVolatile.homeWrites.map fun w => w.1.val)]

theorem accepts_to_return {api g table socket s endpoint payload}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (nonempty : (datagramLayout socket endpoint).length ≠ 0) (count : Nat) (countFit : count ≤ payload.length) :
    let request : Request := ⟨socket.descriptor, socket.identity,
      (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte, payload⟩
    ∃ trace t, Finished api g table socket s t trace [(request, .accepted count)] ∧ trace.length ≤ 70 ∧
      Returned api s t ∧ Linux.encodeEvent s t {} ∧
      trace = observedSend api s socket endpoint payload ++ replyTestTrace s ++ returnTailTrace s := by
  obtain ⟨_, native, before, len, atSend, live, sp, ret, args, stable, requested, saved, event, _, callsObserved, argsObserved⟩ :=
    native_reachable entry nonempty
  have desc : (asRequest native socket).descriptor = socket.descriptor := by rw [requested]
  have valid : (Completion.accepted count).Valid .windows (asRequest native socket) := requested.symm ▸ countFit
  have send := send_reply_reached entry (.accepted count) live atSend args desc valid
  let after := api.sendReturn (.accepted count) native
  have testPC : after.rip = s.rip + 128 := by
    exact ret.trans (by simp [returnPC, callOffset, BitVec.add_assoc])
  obtain ⟨keep, spills, initialized⟩ := native_return_preserved entry stable saved event sp
    api.sendVolatile (replyRegister (.accepted count))
  obtain ⟨_, branch, branchLen, branchObserved⟩ := reply_replay entry .accepted (v := after) keep live testPC
  have pc := accepted_pc testPC count (Nat.le_trans countFit entry.checkedAction.2)
    (native_result api.sendVolatile (replyRegister (.accepted count)) native)
  obtain ⟨_, t, back, backLen, same, abi, backObserved⟩ :=
    tail_replay (v := branchReply after) entry .accepted live keep (native_sp_back sp) pc spills
  have full := before.append (.extend send (branch.append back))
  rw [requested] at full
  refine ⟨_, t, ⟨.accepted, full, abi.pc⟩, ?_, abi, Linux.event_copy {} same initialized, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [observedSend, callsObserved, argsObserved, atSend, sp, branchObserved, backObserved,
      List.append_assoc, List.cons_append]

theorem fails_to_return {api g table socket s endpoint payload}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (nonempty : (datagramLayout socket endpoint).length ≠ 0) (code : UInt32)
    (codeOK : 0 < code.toNat ∧ code.toNat < 2^31) :
    let request : Request := ⟨socket.descriptor, socket.identity,
      (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte, payload⟩
    ∃ trace t, Finished api g table socket s t trace [(request, .rejected code)] ∧ trace.length ≤ 75 ∧
      Returned api s t ∧ Linux.encodeEvent s t {error := UInt64.ofNat code.toNat} ∧
      trace = observedSend api s socket endpoint payload ++ replyTestTrace s ++
        lastErrorTrace api s ++ storeTrace s ++ returnTailTrace s := by
  obtain ⟨_, native, before, len, atSend, live, sp, ret, args, stable, requested, saved, event, ptr,
    callsObserved, argsObserved⟩ := native_reachable entry nonempty
  have desc : (asRequest native socket).descriptor = socket.descriptor := by rw [requested]
  have send := send_reply_reached entry (.rejected code) live atSend args desc codeOK
  let after := api.sendReturn (.rejected code) native
  have testPC : after.rip = s.rip + 128 := by
    exact ret.trans (by simp [returnPC, callOffset, BitVec.add_assoc])
  obtain ⟨keep, spills, initialized⟩ := native_return_preserved entry stable saved event sp
    api.sendVolatile (replyRegister (.rejected code))
  obtain ⟨_, branch, branchLen, branchObserved⟩ :=
    reply_replay entry (.errorPending code) (v := after) keep live testPC
  have pc := rejected_pc testPC (native_result api.sendVolatile (replyRegister (.rejected code)) native)
  obtain ⟨v, getError, ready, atStore, stack, pointer, value, vFrame, vSaved, vEvent⟩ :=
    last_error_replay entry code pc live (native_sp_back sp) keep spills initialized ptr
  obtain ⟨_, t, finish, finishLen, abi, published, finishObserved⟩ :=
    rejects_to_return entry .errorRead ready vFrame vSaved vEvent atStore stack pointer
  have history := before.append (.extend send (branch.append (getError.append finish)))
  rw [requested] at history
  rw [value] at published
  refine ⟨_, t, ⟨.errorRead, history, abi.pc⟩, ?_, abi, published, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, lastErrorTrace, importTrace]
    omega
  · simp only [observedSend, callsObserved, argsObserved, atSend, sp, branchObserved, finishObserved,
      List.append_assoc, List.cons_append]

end Discv5.ShellSend.X86_64.Windows
