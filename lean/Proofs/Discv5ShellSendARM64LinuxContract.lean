import Proofs.Discv5ShellSendARM64LinuxDeterminism

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def expectedTrace (socket : Socket) (action : Action) (c : Completion) (s : State) : List Observation :=
  match action with
  | .other _ => (callerTrace s ++ eventWriteTrace s) ++ epilogueTrace s
  | .send dest payload =>
    let child := Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s)
    if (sockaddr .linux socket.family dest).length = 0 then
      (throughChild s child ++ eventWriteTrace s) ++ epilogueTrace s
    else issuedTrace socket dest payload s child c

def publishedEvent (socket : Socket) (action : Action) (c : Completion) : SentEvent :=
  match action with
  | .other _ => {error := 22}
  | .send dest _ =>
    if (sockaddr .linux socket.family dest).length = 0 then {error := 97}
    else {error := c.error}

structure Facts (socket : Socket) (action : Action) (c : Completion) (s t : State)
    (trace : List Observation) (effects : List SendEffect) : Prop where
  traceEq : trace = expectedTrace socket action c s
  result : Result .linux socket action 0 (publishedEvent socket action c) (decodedEffects socket effects)
  output : encodeEvent s t (publishedEvent socket action c)
  registers : abiRegisters s t
  stack : t.sp = s.sp
  status : t.readReg64 .x0 = 0#64
  live : t.status = .Running
  ambient : Ambient s t
  memory : MemoryFrame s t

theorem routeIssue {socket dest payload} (present : (sockaddr .linux socket.family dest).length ≠ 0) :
    route .linux socket (.send dest payload) =
      .issue ⟨socket.descriptor, socket.identity,
        (List.range (sockaddr .linux socket.family dest).length).map (sockaddr .linux socket.family dest).byte,
        payload⟩ := by
  simp only [route, if_neg present]

theorem routeFamilyReject {socket dest payload} (empty : (sockaddr .linux socket.family dest).length = 0) :
    route .linux socket (.send dest payload) = .rejected {error := 97} := by
  simp only [route, if_pos empty]
  rfl

theorem issuedEffect (socket : Socket) (dest : UDPEndpoint) (payload : List UInt8) (s : State) (c : Completion) :
    decodedEffects socket [retainedCall socket dest payload s c] =
      [(⟨socket.descriptor, socket.identity,
        (List.range (sockaddr .linux socket.family dest).length).map (sockaddr .linux socket.family dest).byte,
        payload⟩, c)] := by
  unfold decodedEffects retainedCall nativeCall
  have descriptor : UInt64.ofNat socket.descriptor.toBitVec.toNat = socket.descriptor := UInt64.ofNat_toNat
  simp only [List.map_cons, List.map_nil, descriptor]

theorem produce {table socket act s c} (entry : Entry table socket act s) (os : EnvironmentReady socket act c) :
    ∃ t trace effects, Finished c s t trace effects ∧ Facts socket act c s t trace effects := by
  cases act with
  | other kind =>
    have run := nonSendOutcome entry c
    exact ⟨_, _, _, run.walk,
      ⟨rfl, .rejected rfl, run.output, run.registers, run.stack, run.status, run.live, run.ambient, run.memory⟩⟩
  | send dest payload =>
    obtain ⟨events, u, child, _, _⟩ := childContinuation entry c
    have exactTrace := (Discv5.ShellSockaddr.ARM64.Linux.complete (childEntry entry) child).traceEq
    by_cases empty : (sockaddr .linux socket.family dest).length = 0
    · have run := familyRejectOutcome entry c child empty
      refine ⟨_, _, _, run.walk,
        ⟨?_, ?_, ?_, run.registers, run.stack, run.status, run.live, run.ambient, run.memory⟩⟩
      · simp only [expectedTrace, if_pos empty, exactTrace]
      · simpa only [publishedEvent, if_pos empty] using
          (Result.rejected (routeFamilyReject (payload := payload) empty))
      · simpa only [publishedEvent, if_pos empty] using run.output
    · have routed := routeIssue (payload := payload) empty
      have valid := os _ routed
      cases c with
      | accepted count =>
        have run := acceptOutcome entry count child empty valid
        refine ⟨_, _, _, run.walk,
          ⟨?_, ?_, ?_, run.registers, run.stack, run.status, run.live, run.ambient, run.memory⟩⟩
        · simp only [expectedTrace, if_neg empty, exactTrace]
        · rw [issuedEffect]
          simpa only [publishedEvent, if_neg empty] using (Result.os routed valid)
        · simpa only [publishedEvent, if_neg empty] using run.output
      | rejected errno =>
        have run := rejectOutcome entry errno child empty valid.1 valid.2
        refine ⟨_, _, _, run.walk,
          ⟨?_, ?_, ?_, run.registers, run.stack, run.status, run.live, run.ambient, run.memory⟩⟩
        · simp only [expectedTrace, if_neg empty, exactTrace]
        · rw [issuedEffect]
          simpa only [publishedEvent, if_neg empty] using (Result.os routed valid)
        · simpa only [publishedEvent, if_neg empty] using run.output

theorem complete {table socket act s c t trace effects}
    (entry : Entry table socket act s) (os : EnvironmentReady socket act c) (done : Finished c s t trace effects) :
    Facts socket act c s t trace effects := by
  obtain ⟨u, events, io, model, facts⟩ := produce entry os
  obtain ⟨rfl, rfl, rfl⟩ := finishedUnique entry done model
  exact facts

theorem upperCost (socket : Socket) (action : Action) (c : Completion) (s : State) :
    (expectedTrace socket action c s).length ≤ 65 := by
  cases action with
  | other => change 24 ≤ 65; decide
  | send dest payload =>
    have child := Discv5.ShellSockaddr.ARM64.Linux.trace_bound (atChild s)
    by_cases none : (sockaddr .linux socket.family dest).length = 0
    · simp only [expectedTrace, if_pos none, List.length_append, throughChild, List.length_map]
      change 17 + 4 + _ + 2 + 1 + 6 ≤ 65
      omega
    · cases c <;> simp only [expectedTrace, if_neg none, issuedTrace, List.length_append, throughChild, List.length_map]
      · change 17 + 4 + _ + 2 + 9 + 2 + 6 ≤ 65
        omega
      · change 17 + 4 + _ + 2 + 9 + 3 + 6 ≤ 65
        omega

end Discv5.ShellSend.ARM64.Linux
