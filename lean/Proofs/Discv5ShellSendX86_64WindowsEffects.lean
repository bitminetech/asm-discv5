import Proofs.Discv5ShellSendX86_64WindowsContract

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

theorem Replay.firstReturn {api g table socket base stop p s trace effects q t}
    (run : Replay api g table socket base stop p s trace effects q t) (stopPC : s.rip = stop) :
    t = s ∧ p = q ∧ trace = [] ∧ effects = [] := by
  cases run with
  | empty => exact ⟨rfl, rfl, rfl, rfl⟩
  | extend next _ => exact False.elim (next.away stopPC)

theorem Edge.peer {api g table socket base stop p s trace effects q t}
    (edge : Edge api g table socket base stop p s trace effects q t)
    (fd : UInt64) (other : Option Nat) (peer : PeerMayReplace socket fd) :
    Edge api g (replace table fd other) socket base stop p s trace effects q t := by
  cases edge with
  | instruction site live away pc fetch step => exact .instruction site live away pc fetch step
  | child away pc done => exact .child away pc done
  | send away native =>
    obtain ⟨live, pc, permitted, issue, complete, result⟩ := native
    cases issue with
    | issue owned desc ident =>
      cases complete with
      | complete _ valid =>
        have now := peer_preserves_ownership owned peer (identity := other)
        exact .send away ⟨live, pc, permitted, .issue now desc ident, .complete now valid, result⟩
  | error away native => exact .error away native

theorem Replay.peer {api g table socket base stop p s trace effects q t}
    (run : Replay api g table socket base stop p s trace effects q t)
    (fd : UInt64) (other : Option Nat) (peer : PeerMayReplace socket fd) :
    Replay api g (replace table fd other) socket base stop p s trace effects q t := by
  induction run with
  | empty => exact .empty _ _
  | extend edge _ tail => exact .extend (edge.peer fd other peer) tail

def Phase.issued : Phase → Nat
  | .idle => 0
  | .accepted | .errorPending _ | .errorRead => 1

def sendsCount (trace : List Observation) : Nat :=
  (trace.filter fun e => match e with | .send .. => true | _ => false).length

theorem Edge.sendCount {api g table socket base stop p s trace effects q t}
    (edge : Edge api g table socket base stop p s trace effects q t) :
    p.issued + effects.length = q.issued ∧ sendsCount trace = effects.length := by
  cases edge with
  | instruction site live away pc fetch step => exact ⟨rfl, rfl⟩
  | child away pc done => simp [sendsCount, List.filter_map, Function.comp_def]
  | @send s t c away native => cases c <;> exact ⟨rfl, rfl⟩
  | error away native => exact ⟨rfl, rfl⟩

theorem Replay.sendCount {api g table socket base stop p s trace effects q t}
    (run : Replay api g table socket base stop p s trace effects q t) :
    p.issued + effects.length = q.issued ∧ sendsCount trace = effects.length := by
  induction run with
  | empty => exact ⟨rfl, rfl⟩
  | extend edge _ tail =>
    have head := edge.sendCount
    simp only [List.length_append, sendsCount, List.filter_append] at tail head ⊢
    omega

theorem Finished.atMostOneSend {api g table socket s t trace effects}
    (run : Finished api g table socket s t trace effects) :
    sendsCount trace = effects.length ∧ effects.length ≤ 1 := by
  obtain ⟨p, replay, _⟩ := run
  obtain ⟨balance,count⟩ := replay.sendCount
  exact ⟨count, by cases p <;> simp_all [Phase.issued]⟩

def errorCalls (trace : List Observation) : Nat :=
  (trace.filter fun o => match o with | .error .. => true | _ => false).length

private theorem errorAppend (p q : List Observation) : errorCalls (p ++ q) = errorCalls p + errorCalls q := by
  simp only [errorCalls, List.filter_append, List.length_append]

private theorem no_child_error (o : List Discv5.Action.X86_64.Access) :
    errorCalls (o.map Observation.child) = 0 := by
  induction o with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem exact_error_calls (api : APIs) (s : Cpu) (socket : Socket)
    (act : Action) (c : Completion) :
    errorCalls (expectedTrace api s socket act c) =
      match route .windows socket act with
      | .rejected _ => 0
      | .issue _ => match c with | .accepted _ => 0 | .rejected _ => 1 := by
  have dest : errorCalls (destinationTrace s) = 0 := by
    simp only [destinationTrace, errorAppend, no_child_error,
      show errorCalls (headTrace s) = 0 from rfl,
      show errorCalls (dispatchTrace s) = 0 from rfl,
      show errorCalls (childSetupTrace s) = 0 from rfl,
      show errorCalls (routeTrace s) = 0 from rfl, Nat.add_zero]
  have sent (a : Discv5.ShellSockaddr.UDPEndpoint) n : errorCalls (observedSend api s socket a n) = 0 := by
    simp only [observedSend, sendPrefixTrace, errorAppend, dest,
      show errorCalls (argumentTrace s) = 0 from rfl,
      show errorCalls (importTrace s .sendto) = 0 from rfl,
      show errorCalls [.send api.sendto (issuedArguments s socket a n) (s.regs.rsp - 240) (api.sendVolatile.homeWrites.map fun w => w.1.val)] = 0 from rfl,
      Nat.add_zero]
  have tail : errorCalls (returnTailTrace s) = 0 := rfl
  have store : errorCalls (storeTrace s) = 0 := rfl
  have branch : errorCalls (replyTestTrace s) = 0 := rfl
  have query : errorCalls (lastErrorTrace api s) = 1 := rfl
  cases act with
  | other => rfl
  | send a p =>
    by_cases empty : (datagramLayout socket a).length = 0
    · have blocked : (sockaddr .windows socket.family a).length = 0 := empty
      simp only [expectedTrace, empty, if_true, route, blocked, errorAppend, dest, tail, store, Nat.add_zero]
    · have allowed : (sockaddr .windows socket.family a).length ≠ 0 := empty
      cases c <;>
        simp only [expectedTrace, if_neg empty, route, if_neg allowed, errorAppend, sent, tail,
          branch, store, query, Nat.add_zero, Nat.zero_add]

def Causal (table : DescriptorTable) (socket : Socket) : Request × Completion → Prop
  | (request, completion) =>
    NativeSend .windows socket .idle table (.outstanding request) table ∧
    NativeSend .windows socket (.outstanding request) table (.completed request completion) table ∧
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
      | error => cases current
      | send _ native =>
        obtain rfl := List.mem_singleton.mp current
        exact ⟨native.2.2.2.1, native.2.2.2.2.1, rfl⟩
    · exact ih op later

def Delivered (table : DescriptorTable) (socket : Socket) (act : Action) (trace : List Observation)
    (effects : List (Request × Completion)) : Prop :=
  Owns table socket ∧ sendsCount trace = effects.length ∧
    (∀ op ∈ effects, Causal table socket op) ∧
    ∃ event, Result .windows socket act 0 event effects ∧
      errorCalls trace = match route .windows socket act with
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
  rw [observed, exact_error_calls]
  cases result with
  | rejected route => rw [route]
  | @os request c route valid =>
    have same : c = reply := fixed (request, c) (by simp)
    rw [route, ← same]
    cases c <;> rfl

end Discv5.ShellSend.X86_64.Windows
