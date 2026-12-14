import Proofs.Discv5ShellSendX86_64WindowsDeterminism

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

def Ready (socket : Socket) (act : Action) (reply : Completion) : Prop :=
  match route .windows socket act with
  | .rejected _ => True
  | .issue request => reply.Valid .windows request

def expectedTrace (api : APIs) (s : Cpu) (socket : Socket) (act : Action)
    (reply : Completion) : List Observation :=
  match act with
  | .other _ => headTrace s ++ dispatchTrace s ++ storeTrace s ++ returnTailTrace s
  | .send endpoint payload =>
    if (datagramLayout socket endpoint).length = 0 then
      destinationTrace s ++ storeTrace s ++ returnTailTrace s
    else
      match reply with
      | .accepted _ => observedSend api s socket endpoint payload ++ replyTestTrace s ++ returnTailTrace s
      | .rejected _ => observedSend api s socket endpoint payload ++ replyTestTrace s ++
          lastErrorTrace api s ++ storeTrace s ++ returnTailTrace s

theorem returns_canonical {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (reply : Completion) (ready : Ready socket act reply) :
    ∃ trace effects t event, Finished api g table socket s t trace effects ∧
      Compatible reply effects ∧ trace.length ≤ 75 ∧ Returned api s t ∧ Linux.encodeEvent s t event ∧
      Result .windows socket act 0 event effects ∧ trace = expectedTrace api s socket act reply := by
  cases act with
  | other kind =>
    obtain ⟨trace, t, finished, length, abi, output, observed⟩ := rejects_action_kind entry
    exact ⟨trace, [], t, {error := 10022}, finished, by simp [Compatible], by omega, abi, output, .rejected rfl, observed⟩
  | send endpoint payload =>
    have actual : Discv5.ShellSockaddr.sockaddr .windows socket.family endpoint = datagramLayout socket endpoint := rfl
    by_cases blocked : (datagramLayout socket endpoint).length = 0
    · obtain ⟨trace, t, finished, length, abi, output, observed⟩ := rejects_address_family entry blocked
      exact ⟨trace, [], t, {error := 10047}, finished, by simp [Compatible], by omega, abi, output,
        .rejected (by simp [route, actual, blocked, unsupportedFamily]),
        by simpa only [expectedTrace, blocked, if_true] using observed⟩
    · let request : Request := ⟨socket.descriptor, socket.identity,
        (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte, payload⟩
      have decision : route .windows socket (.send endpoint payload) = .issue request := by
        simp [route, actual, blocked, request]
      have valid : reply.Valid .windows request := by
        unfold Ready at ready
        rw [decision] at ready
        exact ready
      cases reply with
      | accepted count =>
        obtain ⟨trace, t, finished, length, abi, output, observed⟩ := accepts_to_return entry blocked count valid
        exact ⟨trace, [(request, .accepted count)], t, {}, finished, by simp [Compatible], by omega,
          abi, output, .os decision valid,
          by simpa only [expectedTrace, blocked, if_false] using observed⟩
      | rejected code =>
        obtain ⟨trace, t, finished, length, abi, output, observed⟩ := fails_to_return entry blocked code valid
        exact ⟨trace, [(request, .rejected code)], t, {error := UInt64.ofNat code.toNat}, finished,
          by simp [Compatible], length, abi, output, .os decision valid,
          by simpa only [expectedTrace, blocked, if_false] using observed⟩

theorem returned_reference {api g table socket act s t trace effects reply}
    (entry : ScopedEntry api g table socket act s) (ready : Ready socket act reply)
    (finished : Finished api g table socket s t trace effects) (allowed : Compatible reply effects) :
    ∃ event, Returned api s t ∧ Linux.encodeEvent s t event ∧
      Result .windows socket act (UInt64.ofBitVec t.regs.rax) event effects ∧ trace.length ≤ 75 ∧
      trace = expectedTrace api s socket act reply := by
  obtain ⟨canonical, operations, final, result, closure, fixed, length, abi, output, reference, expectedTraceEq⟩ :=
    returns_canonical entry reply ready
  obtain ⟨_, run, atReturn⟩ := finished
  obtain ⟨_, expected, returned⟩ := closure
  obtain ⟨rfl, rfl, _, rfl⟩ := run.unique (disjointPC entry) reply expected allowed fixed atReturn returned
  refine ⟨result, abi, output, ?_, length, expectedTraceEq⟩
  rw [abi.result]
  exact reference

theorem Replay.length_prefix {api g table socket base stop p s a b x y q r t u}
    (separate : DisjointPC base api) (reply : Completion)
    (short : Replay api g table socket base stop p s a x q t)
    (full : Replay api g table socket base stop p s b y r u)
    (aReply : Compatible reply x) (bReply : Compatible reply y) (ends : u.rip = stop) : a.length ≤ b.length := by
  induction short generalizing b y r u with
  | empty => simp
  | extend edge run ih =>
    cases full with
    | empty => exact (edge.away ends).elim
    | extend next suffix =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := edge.unique separate reply next aReply.head bReply.head
      have shorter := ih suffix aReply.tail bReply.tail ends
      simp only [List.length_append]
      omega

end Discv5.ShellSend.X86_64.Windows
