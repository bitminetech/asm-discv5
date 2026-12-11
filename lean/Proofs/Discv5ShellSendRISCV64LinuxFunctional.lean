import Proofs.Discv5ShellSendRISCV64LinuxDeterminism

namespace Discv5.ShellSend.RISCV64.Linux

set_option linter.unusedSimpArgs false

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ShellSockaddr (sockaddr encoded)

theorem layoutLength (family : UInt64) (endpoint : Discv5.ShellSockaddr.UDPEndpoint) :
    (sockaddr .linux family endpoint).length = publicLayoutLength family (endpointTag endpoint) := by
  cases endpoint <;> simp only [sockaddr, endpointTag, publicLayoutLength] <;>
    split <;> simp_all [encoded] <;> split <;> simp_all

def publicRun (p : PublicAddresses) (fd family : UInt64) (shape : Option (Address × Nat))
    (error : UInt64) : List Observation :=
  let native := fun slots => slots.map (plannedNative p)
  let before := native [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  let body := match shape with
    | none => native [39]
    | some (tag, size) =>
      let length := publicLayoutLength family tag
      native [20,21,22,23] ++ childPlan p family.toBitVec tag ++
        if length = 0 then native [24,25,39]
        else native [24,25,26,27,28,29,30,31,32] ++ [plannedSend p fd.toBitVec size length] ++
          native (if error = 0 then [34,35,36,37] else [34,35,36,38,39])
  before ++ body ++ native [40,41,42,43,44,45,46,47,48,49]

structure Verified (place : Placement) (table : DescriptorTable) (socket : Socket)
    (action : Action) (completion : Completion) (initial : Machine) (state : RunState) : Prop where
  complete : Finished place completion initial state.machine state.trace state.effects
  reference : ∃ event, encodeEvent place initial state.machine event ∧
    Result .linux socket action (UInt64.ofBitVec (readGPR state.machine (r 10)))
      event (decodedEffects socket state.effects)
  trace : state.trace = publicRun (publicAddresses initial) socket.descriptor socket.family
    (publicShape action) completion.error
  event : encodeEvent place initial state.machine
    (publicEvent socket.family (publicShape action) completion.error)
  count : state.trace.length ≤ 82
  stack : state.machine.regs.get? .x2 = initial.regs.get? .x2
  saved : ∀ i : Fin 7, (savedRegister i).read state.machine = (savedRegister i).read initial
  frame : Kept place initial initial state.machine
  authority : ∀ observation ∈ state.trace, Granted place initial action observation
  mirrored : Mirrored place completion initial action initial state.trace state.effects state.machine

private theorem finishVerified {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {completion : Completion} {initial : Machine} {state : RunState}
    {rf : Registers} {event : SentEvent}
    (entry : Entry place table socket action initial) (known : agrees initial rf)
    (ready : EventReady place completion initial action rf state event.error.toBitVec)
    (shape : event.size = 24 ∧ event.kind = 7)
    (documented : event = publicEvent socket.family (publicShape action) completion.error)
    (trace : state.trace ++ nativePlan initial [40,41,42,43,44,45,46,47,48,49] =
      publicRun (publicAddresses initial) socket.descriptor socket.family (publicShape action) completion.error)
    (count : state.trace.length ≤ 72)
    (result : Result .linux socket action 0 event (decodedEffects socket state.effects)) :
    ∃ after, Verified place table socket action completion initial after := by
  obtain ⟨after, restored⟩ := restoreCaller entry known ready.reached ready.stack ready.frame
  have status : readGPR after.machine (r 10) = 0#64 :=
    (readArgument restored.reached.regs .a0).trans restored.value
  have encoded : encodeEvent place initial after.machine event := by
    unfold encodeEvent
    rw [shape.1, shape.2]
    exact ⟨ready.size.sameMemory restored.memory, ready.kind.sameMemory restored.memory,
      ready.result.sameMemory restored.memory⟩
  refine ⟨after, ⟨restored.reached.replay, restored.reached.address⟩, ⟨event, encoded, ?_⟩,
    restored.trace.trans trace, documented ▸ encoded, ?_, ?_, ?_,
    restored.reached.frame, restored.reached.authority, restored.reached.mirrored⟩
  · rw [status, restored.effects]
    exact result
  · rw [restored.count]
    omega
  · exact (restored.reached.regs .stack).trans ((congrArg some restored.stack).trans (known .stack).symm)
  · intro i
    exact (restored.reached.regs _).trans ((congrArg some (restored.callee i)).trans (known _).symm)

theorem runVerified {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {completion : Completion} {initial : Machine}
    (entry : Entry place table socket action initial)
    (environment : EnvironmentReady socket action completion) :
    ∃ final, Verified place table socket action completion initial final := by
  obtain ⟨rf, known⟩ := entry.fullRegisters
  obtain ⟨start, preamble⟩ := preambleReached entry completion rf known
  cases action with
  | other kind =>
    obtain ⟨eventState, ready, count, effects, seen⟩ := invalidKindEvent entry preamble
    refine finishVerified (event := { error := invalidArgument .linux }) entry known ready ⟨rfl, rfl⟩ rfl ?_ (by omega) ?_
    · rw [seen]
      rfl
    · rw [effects]
      exact .rejected rfl
  | send endpoint payload =>
    obtain ⟨packetState, packet, childSeen⟩ := packetReady entry preamble
    let layout := sockaddr .linux socket.family endpoint
    by_cases unsupported : layout.length = 0
    · obtain ⟨eventState, ready, count, effects, seen⟩ := unsupportedEvent entry packet unsupported
      have shape : publicLayoutLength socket.family (endpointTag endpoint) = 0 :=
        (layoutLength socket.family endpoint).symm.trans unsupported
      refine finishVerified (event := { error := unsupportedFamily .linux }) entry known ready ⟨rfl, rfl⟩
        ?_ ?_ (by omega) ?_
      · simp only [publicEvent, publicShape, shape, if_true]
      · rw [seen, childSeen]
        simp only [publicRun, publicShape, shape, if_true, nativePlan, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_assoc]
      · rw [effects]
        exact .rejected (by unfold route; exact if_pos unsupported)
    · let request : Request := ⟨socket.descriptor, socket.identity,
        (List.range layout.length).map layout.byte, payload⟩
      have routeIssue : route .linux socket (.send endpoint payload) = .issue request := by
        unfold route
        change (if layout.length = 0 then _ else _) = _
        rw [if_neg unsupported]
      have valid := environment request routeIssue
      obtain ⟨issued, sent, sentSeen⟩ := sendPacket entry packet unsupported
      obtain ⟨eventState, ready, statusSeen⟩ := finishCompletion entry sent valid entry.wellFormed.2
      have supported : publicLayoutLength socket.family (endpointTag endpoint) ≠ 0 :=
        fun bad => unsupported ((layoutLength socket.family endpoint).trans bad)
      refine finishVerified (event := { error := completion.error }) entry known ready.event ⟨rfl, rfl⟩
        ?_ ?_ ready.count ?_
      · simp only [publicEvent, publicShape, if_neg supported]
      · rw [statusSeen, sentSeen, childSeen]
        simp only [publicRun, publicShape, if_neg supported, layoutLength, nativePlan, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_assoc]
      · rw [ready.effects]
        have effects : decodedEffects socket
            [⟨expectedCall initial socket payload layout, payload,
              List.map layout.byte (List.range layout.length), completion⟩] = [(request, completion)] := by
          simp [decodedEffects, expectedCall, plannedCall, request]
        rw [effects]
        exact .os routeIssue valid

theorem exactVerified {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {completion : Completion} {initial final : Machine}
    {trace : List Observation} {effects : List Effect}
    (entry : Entry place table socket action initial)
    (environment : EnvironmentReady socket action completion)
    (finished : Finished place completion initial final trace effects) :
    ∃ rf, Verified place table socket action completion initial ⟨final, rf, trace, effects⟩ := by
  obtain ⟨result, verified⟩ := runVerified entry environment
  obtain ⟨same, traceEq, effectsEq⟩ := finished.unique verified.complete
  exact ⟨result.registers, same.symm ▸ traceEq.symm ▸ effectsEq.symm ▸ verified⟩

end Discv5.ShellSend.RISCV64.Linux
