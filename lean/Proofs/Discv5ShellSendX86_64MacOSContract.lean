import Proofs.Discv5ShellSendX86_64MacOSDeterminism

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

def Ready (socket : Socket) (act : Action) (reply : Completion) : Prop :=
  match route .macos socket act with
  | .rejected _ => True
  | .issue request => reply.Valid .macos request

theorem returns_canonical {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (reply : Completion) (ready : Ready socket act reply) :
    ∃ trace effects t event, Finished api g table socket s t trace effects ∧
      Compatible reply effects ∧ trace.length ≤ 73 ∧ Returned api s t ∧ Linux.encodeEvent s t event ∧
      Result .macos socket act 0 event effects := by
  cases act with
  | other kind =>
    obtain ⟨trace, t, finished, length, abi, output⟩ := rejects_action_kind entry
    exact ⟨trace, [], t, {error := 22}, finished, by simp [Compatible], by omega, abi, output, .rejected rfl⟩
  | send endpoint payload =>
    have actual : Discv5.ShellSockaddr.sockaddr .macos socket.family endpoint = datagramLayout socket endpoint := rfl
    by_cases blocked : (datagramLayout socket endpoint).length = 0
    · obtain ⟨trace, t, finished, length, abi, output⟩ := rejects_address_family entry blocked
      exact ⟨trace, [], t, {error := 47}, finished, by simp [Compatible], by omega, abi, output,
        .rejected (by simp [route, actual, blocked, unsupportedFamily])⟩
    · let request : Request := ⟨socket.descriptor, socket.identity,
        (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte, payload⟩
      have decision : route .macos socket (.send endpoint payload) = .issue request := by
        simp [route, actual, blocked, request]
      have valid : reply.Valid .macos request := by
        unfold Ready at ready
        rw [decision] at ready
        exact ready
      cases reply with
      | accepted count =>
        obtain ⟨trace, t, finished, length, abi, output⟩ := accepts_to_return entry blocked count valid
        exact ⟨trace, [(request, .accepted count)], t, {}, finished, by simp [Compatible], by omega,
          abi, output, .os decision valid⟩
      | rejected code =>
        obtain ⟨trace, t, finished, length, abi, output⟩ := fails_to_return entry blocked code valid
        exact ⟨trace, [(request, .rejected code)], t, {error := UInt64.ofNat code.toNat}, finished,
          by simp [Compatible], length, abi, output, .os decision valid⟩

theorem returned_reference {api g table socket act s t trace effects reply}
    (entry : ScopedEntry api g table socket act s) (ready : Ready socket act reply)
    (finished : Finished api g table socket s t trace effects) (allowed : Compatible reply effects) :
    ∃ event, Returned api s t ∧ Linux.encodeEvent s t event ∧
      Result .macos socket act (UInt64.ofBitVec t.regs.rax) event effects ∧ trace.length ≤ 73 := by
  obtain ⟨canonical, operations, final, result, closure, fixed, length, abi, output, reference⟩ :=
    returns_canonical entry reply ready
  obtain ⟨_, run, atReturn⟩ := finished
  obtain ⟨_, expected, returned⟩ := closure
  obtain ⟨rfl, rfl, _, rfl⟩ := run.unique (disjointPC entry) reply expected allowed fixed atReturn returned
  refine ⟨result, abi, output, ?_, length⟩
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

end Discv5.ShellSend.X86_64.MacOS
