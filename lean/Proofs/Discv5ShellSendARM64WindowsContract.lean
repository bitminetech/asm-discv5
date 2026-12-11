import Proofs.Discv5ShellSendARM64WindowsDeterminism
import Proofs.Discv5ShellSendARM64WindowsResult

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def expectedTrace (sendAPI errorAPI : Address) (socket : Socket) (action : Action) (c : Completion) (s : State) : List Observation :=
  match action with
  | .other _ => (callerTrace s ++ eventWriteTrace s) ++ epilogueTrace s
  | .send dest payload =>
    let child := Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s)
    if (sockaddr .windows socket.family dest).length = 0 then
      (throughChild s child ++ eventWriteTrace s) ++ epilogueTrace s
    else
      let call := (effect socket dest payload s c).call
      let status := issueTrace s sendAPI child call ++ statusTrace s.pc
      match c with
      | .accepted _ => status ++ epilogueTrace s
      | .rejected _ => ((status ++ errorTrace s errorAPI) ++ eventWriteTrace s) ++ epilogueTrace s

def publishedEvent (socket : Socket) (action : Action) (c : Completion) : SentEvent :=
  match action with
  | .other _ => {error := 10022}
  | .send dest _ =>
    if (sockaddr .windows socket.family dest).length = 0 then {error := 10047}
    else {error := c.error}

structure Facts (sendAPI errorAPI : Address) (socket : Socket) (action : Action) (c : Completion) (s t : State)
    (trace : List Observation) (effects : List SendEffect) : Prop where
  traceEq : trace = expectedTrace sendAPI errorAPI socket action c s
  result : Result .windows socket action 0 (publishedEvent socket action c) (decodedEffects socket effects)
  output : encodeEvent s t (publishedEvent socket action c)
  registers : abiRegisters s t
  stack : t.sp = s.sp
  status : t.readReg64 .x0 = 0#64
  live : t.status = .Running
  ambient : Ambient s t
  memory : MemoryFrame s t

theorem routeIssue {socket dest payload} (present : (sockaddr .windows socket.family dest).length ≠ 0) :
    route .windows socket (.send dest payload) =
      .issue ⟨socket.descriptor, socket.identity,
        (List.range (sockaddr .windows socket.family dest).length).map (sockaddr .windows socket.family dest).byte,
        payload⟩ := by
  simp only [route, if_neg present]

theorem routeFamilyReject {socket dest payload} (empty : (sockaddr .windows socket.family dest).length = 0) :
    route .windows socket (.send dest payload) = .rejected {error := 10047} := by
  simp only [route, if_pos empty]
  rfl

theorem issuedEffect (socket : Socket) (dest : UDPEndpoint) (payload : List UInt8) (s : State) (c : Completion) :
    decodedEffects socket [effect socket dest payload s c] =
      [(⟨socket.descriptor, socket.identity,
        (List.range (sockaddr .windows socket.family dest).length).map (sockaddr .windows socket.family dest).byte,
        payload⟩, c)] := by
  unfold decodedEffects effect nativeCall
  have descriptor : UInt64.ofNat socket.descriptor.toBitVec.toNat = socket.descriptor := UInt64.ofNat_toNat
  simp only [List.map_cons, List.map_nil, descriptor]

theorem produce {sendAPI errorAPI table socket act s env} (entry : Entry sendAPI errorAPI table socket act s) (os : env.Ready socket act) :
    ∃ t trace effects, Finished env sendAPI errorAPI s t trace effects ∧ Facts sendAPI errorAPI socket act env.completion s t trace effects := by
  cases act with
  | other kind =>
    have run := nonSendOutcome entry env
    exact ⟨_, _, _, ⟨_, run.walk, run.returned⟩,
      ⟨rfl, .rejected rfl, run.output, run.registers, run.stack, run.status, run.live, run.ambient, run.memory⟩⟩
  | send dest payload =>
    obtain ⟨events, u, child, _, _⟩ := childContinuation entry env
    have exactTrace := (Discv5.ShellSockaddr.ARM64.Windows.complete (childEntry entry) child).traceEq
    by_cases empty : (sockaddr .windows socket.family dest).length = 0
    · have run := familyRejectOutcome entry env child empty
      refine ⟨_, _, _, ⟨_, run.walk, run.returned⟩,
        ⟨?_, ?_, ?_, run.registers, run.stack, run.status, run.live, run.ambient, run.memory⟩⟩
      · simp only [expectedTrace, if_pos empty, exactTrace]
      · simpa only [publishedEvent, if_pos empty] using
          (Result.rejected (routeFamilyReject (payload := payload) empty))
      · simpa only [publishedEvent, if_pos empty] using run.output
    · have routed := routeIssue (payload := payload) empty
      have valid := os _ routed
      cases found : env.completion with
      | accepted count =>
        have run := acceptOutcome entry env child empty found (by simpa [found, Completion.Valid] using valid)
        refine ⟨_, _, _, ⟨_, run.walk, run.returned⟩,
          ⟨?_, ?_, ?_, run.registers, run.stack, run.status, run.live, run.ambient, run.memory⟩⟩
        · simp only [expectedTrace, if_neg empty, exactTrace, found]
        · rw [issuedEffect]
          simpa only [publishedEvent, if_neg empty, found] using (Result.os routed valid)
        · simpa only [publishedEvent, if_neg empty, found, Completion.error] using run.output
      | rejected errno =>
        have run := rejectOutcome entry env child empty found
        refine ⟨_, _, _, ⟨_, run.walk, run.returned⟩,
          ⟨?_, ?_, ?_, run.registers, run.stack, run.status, run.live, run.ambient, run.memory⟩⟩
        · simp only [expectedTrace, if_neg empty, exactTrace, found]
        · rw [issuedEffect]
          simpa only [publishedEvent, if_neg empty, found] using (Result.os routed valid)
        · simpa only [publishedEvent, if_neg empty, found, Completion.error] using run.output

theorem complete {sendAPI errorAPI table socket act s env t trace effects}
    (entry : Entry sendAPI errorAPI table socket act s) (os : env.Ready socket act) (done : Finished env sendAPI errorAPI s t trace effects) :
    Facts sendAPI errorAPI socket act env.completion s t trace effects := by
  obtain ⟨u, events, io, model, facts⟩ := produce entry os
  obtain ⟨rfl, rfl, rfl⟩ := finishedUnique entry done model
  exact facts

theorem upperCost (sendAPI errorAPI : Address) (socket : Socket) (action : Action) (c : Completion) (s : State) :
    (expectedTrace sendAPI errorAPI socket action c s).length ≤ 75 := by
  cases action with
  | other => change 26 ≤ 75; decide
  | send dest payload =>
    have child := Discv5.ShellSockaddr.ARM64.Linux.trace_bound (atChild s)
    by_cases none : (sockaddr .windows socket.family dest).length = 0
    · simp only [expectedTrace, if_pos none, List.length_append, throughChild, List.length_map]
      change 18 + 4 + _ + 2 + 1 + 7 ≤ 75
      omega
    · cases c <;> simp only [expectedTrace, if_neg none, issueTrace, List.length_append,
        throughChild, List.length_map]
      · change 18 + 4 + _ + 2 + 6 + 5 + 2 + 7 ≤ 75
        omega
      · change 18 + 4 + _ + 2 + 6 + 5 + 2 + 6 + 1 + 7 ≤ 75
        omega

end Discv5.ShellSend.ARM64.Windows
