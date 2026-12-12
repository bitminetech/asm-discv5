import Proofs.Discv5ShellSendX86_64MacOSContract

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

def errnoCalls (trace : List Observation) : Nat :=
  (trace.filter fun o => match o with | .errno .. => true | _ => false).length

private theorem errnoAppend (p q : List Observation) : errnoCalls (p ++ q) = errnoCalls p + errnoCalls q := by
  simp only [errnoCalls, List.filter_append, List.length_append]

private theorem no_child_errno (o : List Discv5.Action.X86_64.Access) :
    errnoCalls (o.map Observation.child) = 0 := by
  induction o with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem exact_errno_calls (api : APIs) (s : Cpu) (socket : Socket)
    (act : Action) (c : Completion) :
    errnoCalls (expectedTrace api s socket act c) =
      match route .macos socket act with
      | .rejected _ => 0
      | .issue _ => match c with | .accepted _ => 0 | .rejected _ => 1 := by
  have dest : errnoCalls (destinationTrace s) = 0 := by
    simp only [destinationTrace, errnoAppend, no_child_errno,
      show errnoCalls (headTrace s) = 0 from rfl,
      show errnoCalls (dispatchTrace s) = 0 from rfl,
      show errnoCalls (childSetupTrace s) = 0 from rfl,
      show errnoCalls (routeTrace s) = 0 from rfl, Nat.add_zero]
  have sent (a : Discv5.ShellSockaddr.UDPEndpoint) n : errnoCalls (observedSend api s socket a n) = 0 := by
    simp only [observedSend, sendPrefixTrace, errnoAppend, dest,
      show errnoCalls (argumentTrace s) = 0 from rfl,
      show errnoCalls [importObservation s .sendto] = 0 from rfl,
      show errnoCalls [.send api.sendto (issuedArguments s socket a n) (s.regs.rsp - 192)] = 0 from rfl,
      Nat.add_zero]
  have tail : errnoCalls (returnTailTrace s) = 0 := rfl
  have store : errnoCalls (storeTrace s) = 0 := rfl
  have branch : errnoCalls (replyTestTrace s) = 0 := rfl
  have query : errnoCalls (errnoTrace api s) = 1 := rfl
  cases act with
  | other => rfl
  | send a p =>
    by_cases empty : (datagramLayout socket a).length = 0
    · have blocked : (sockaddr .macos socket.family a).length = 0 := empty
      simp only [expectedTrace, empty, if_true, route, blocked, errnoAppend, dest, tail, store, Nat.add_zero]
    · have allowed : (sockaddr .macos socket.family a).length ≠ 0 := empty
      cases c <;>
        simp only [expectedTrace, if_neg empty, route, if_neg allowed, errnoAppend, sent, tail,
          branch, store, query, Nat.add_zero, Nat.zero_add]

def Causal (table : DescriptorTable) (socket : Socket) : Request × Completion → Prop
  | (request, completion) =>
    NativeSend .macos socket .idle table (.outstanding request) table ∧
    NativeSend .macos socket (.outstanding request) table (.completed request completion) table ∧
    pending (.completed request completion) = none

private theorem Replay.causal {api g table socket base stop p s trace effects q t}
    (run : Replay api g table socket base stop p s trace effects q t) :
    ∀ op ∈ effects, Causal table socket op := by
  induction run with
  | empty => simp
  | extend edge _ ih =>
    intro op member
    rcases List.mem_append.mp member with current | later
    · cases edge with
      | instruction => cases current
      | child => cases current
      | errno => cases current
      | send _ native =>
        obtain rfl := List.mem_singleton.mp current
        have proved := native_send_causality native
        exact ⟨proved.1, proved.2, rfl⟩
    · exact ih op later

def Delivered (table : DescriptorTable) (socket : Socket) (act : Action) (trace : List Observation)
    (effects : List (Request × Completion)) : Prop :=
  Owns table socket ∧ sendsCount trace = effects.length ∧
    (∀ op ∈ effects, Causal table socket op) ∧
    ∃ event, Result .macos socket act 0 event effects ∧
      errnoCalls trace = match route .macos socket act with
      | .rejected _ => 0
      | .issue _ => match effects with
        | [(_, .rejected _)] => 1
        | _ => 0

theorem delivered {api g entryTable table socket act s t trace effects reply}
    (entry : ScopedEntry api g entryTable socket act s) (ready : Ready socket act reply)
    (finish : Finished api g entryTable socket s t trace effects)
    (run : Finished api g table socket s t trace effects) (fixed : Compatible reply effects)
    (owned : Owns table socket) : Delivered table socket act trace effects := by
  obtain ⟨event, ret, _, result, _, observed⟩ := returned_reference entry ready finish fixed
  rw [ret.result] at result
  obtain ⟨phase, path, _⟩ := run
  refine ⟨owned, path.sendCount.2, path.causal, event, result, ?_⟩
  rw [observed, exact_errno_calls]
  cases result with
  | rejected route => rw [route]
  | @os request c route valid =>
    have same : c = reply := fixed (request, c) (by simp)
    rw [route, ← same]
    cases c <;> rfl

end Discv5.ShellSend.X86_64.MacOS
