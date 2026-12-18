import Models.Discv5ShellOpenWindows
import Proofs.Discv5ShellOpenTransfer

namespace Discv5.ShellOpen.Windows

open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Linux (Word Socket closed)
open Discv5.ShellClose.Windows (Completion ResourceState)
open Discv5.ShellEndpoint (Sockaddr)
open Discv5.Baseline (Address)

variable {e : UDPEndpoint} {owner : Nat} {r : ResourceState} {c : Exchange}

theorem rollback_projection (e : UDPEndpoint) (h : Socket) (q : Replies) (err : UInt32) :
    (rollbackOps q).filterMap (action e h q) = (rollback .windows q h err).effects := by
  cases eq : q.close <;>
    simp [rollbackOps, rollback, action, issue, winsock, eq, Completion.result, dropStartup, failure]

theorem bind_projection (e : UDPEndpoint) (h : Socket) (q : Replies) :
    (bindOps q).filterMap (action e h q) = (bindSocket .windows e q h).effects := by
  cases eq : q.bind with
  | error err =>
    simp only [bindOps, bindSocket, eq, List.filterMap_cons, issue, rollback_projection e h q err]
    simp [action, eq]
  | ok u =>
    cases u
    cases name : q.name with
    | error err =>
      simp only [bindOps, bindSocket, inspectName, eq, name, List.filterMap_cons,
        issue, rollback_projection e h q err]
      simp [action, eq, name]
    | ok addr => simp [bindOps, bindSocket, action, issue, inspectName, eq, name]

theorem mode_projection (e : UDPEndpoint) (h : Socket) (q : Replies) :
    (modeOps q).filterMap (action e h q) = (setMode .windows e q h).effects := by
  cases eq : q.nonblocking with
  | error err =>
    simp only [modeOps, setMode, winsock, ↓reduceIte, eq, List.filterMap_cons, issue,
      rollback_projection e h q err]
    simp [action, eq]
  | ok u =>
    cases u
    simp only [modeOps, setMode, winsock, ↓reduceIte, eq, List.filterMap_cons, issue,
      bind_projection]
    simp [action, eq]

theorem family_projection (e : UDPEndpoint) (h : Socket) (q : Replies) :
    (familyOps e q).filterMap (action e h q) = (setFamily .windows e q h).effects := by
  unfold familyOps setFamily
  split
  · cases eq : q.dual with
    | error err =>
      simp only [List.filterMap_cons, issue, rollback_projection e h q err]
      simp [action, eq, v6only]
    | ok u =>
      cases u
      simp only [List.filterMap_cons, issue, mode_projection]
      simp [action, eq, v6only]
  · exact mode_projection e h q

theorem acquire_projection (e : UDPEndpoint) (q : Replies) :
    (acquireOps e q).filterMap (action e (Linux.allocated q) q) = (acquire .windows e q).effects := by
  cases eq : q.socket with
  | error err => simp [acquireOps, acquire, issue, eq, action, dropStartup, winsock, failure]
  | ok h =>
    simp only [acquireOps, acquire, issue, eq, Linux.allocated, List.filterMap_cons, family_projection]
    simp [action, eq]

theorem projection (e : UDPEndpoint) (q : Replies) :
    (schedule e q).filterMap (action e (Linux.allocated q) q) = (reference .windows e q).effects := by
  cases eq : q.startup with
  | error err => simp [schedule, reference, winsock, issue, eq, action, failure]
  | ok v =>
    by_cases version : v = 0x202
    · simp only [schedule, reference, winsock, issue, eq, version, ↓reduceIte, List.filterMap_cons,
        acquire_projection]
      simp [action, eq, version]
    · simp only [schedule, reference, winsock, issue, eq, ↓reduceIte, if_neg version]
      simp [action, eq, dropStartup, winsock, issue, failure]

theorem authorized_order (e : UDPEndpoint) (q : Replies) :
    Licensed q none (schedule e q) ∧ (schedule e q).length ≤ 9 ∧ (schedule e q).Nodup := by
  have clean (err : UInt32) : Licensed q (some err) (rollbackOps q) := by
    unfold rollbackOps
    split <;> simp [Licensed, pending]
  have binding : Licensed q none (bindOps q) := by
    cases b : q.bind with
    | error err => simp [bindOps, Licensed, pending, errorOf, b, clean]
    | ok u =>
      cases u
      cases nm : q.name <;> simp [bindOps, Licensed, pending, errorOf, b, nm, clean]
  have mode : Licensed q none (modeOps q) := by
    cases m : q.nonblocking <;> simp [modeOps, Licensed, pending, errorOf, m, clean, binding]
  have dual : Licensed q none (familyOps e q) := by
    unfold familyOps
    split
    · cases d : q.dual <;> simp [Licensed, pending, errorOf, d, clean, mode]
    · exact mode
  have acquire : Licensed q none (acquireOps e q) := by
    cases s : q.socket <;> simp [acquireOps, Licensed, pending, errorOf, s, dual]
  constructor
  · unfold schedule
    split
    · simp [Licensed]
    · split <;> simp [Licensed, pending, acquire]
  · unfold schedule acquireOps familyOps modeOps bindOps rollbackOps
    repeat' first | exact by decide | split

theorem record_length (p : Scratch) (e : UDPEndpoint) (h : Socket) (c : Exchange)
    (prior : Option UInt32) (ops : List Operation) : (record p e h c prior ops).length = ops.length := by
  induction ops generalizing prior <;> simp_all [record]

theorem nativeProof (p : Scratch) (env : Ready .windows e owner r c.replies) :
    Corresponds p e c (nativeTrace p e c) (reference .windows e c.replies).effects ∧
    Safe .windows e r .vacant 9 (reference .windows e c.replies) ∧
    (nativeTrace p e c).length ≤ 9 ∧ (schedule e c.replies).Nodup := by
  obtain ⟨licensed, len, nodup⟩ := authorized_order e c.replies
  refine ⟨⟨Linux.allocated c.replies, schedule e c.replies, licensed, ?_, rfl,
    (projection e c.replies).symm⟩, referenceSafe env, ?_, nodup⟩
  · intro op h active
    cases sock : c.replies.socket with
    | ok handle => simp [Linux.allocated, sock]
    | error err =>
      unfold schedule acquireOps at h
      rw [sock] at h
      split at h
      · simp at h
        simp [h] at active
      · split at h <;> simp at h
        · rcases h with rfl | rfl | rfl | rfl <;> simp at active
        · rcases h with rfl | rfl <;> simp at active
  · rwa [nativeTrace, record_length]

def InSpan (ptr : Address) (n : Nat) (a : Address) : Prop :=
  ∃ i : Fin n, a = ptr + BitVec.ofNat 64 i.val

def Writable (a : Address) : Call → Prop
  | .startup _ ptr => InSpan ptr 408 a
  | .ioctl _ _ ptr _ => InSpan ptr 4 a
  | .name _ ptr len _ => InSpan ptr 128 a ∨ InSpan len 4 a
  | _ => False

theorem writesInside (c : Exchange) (call : Call) {a : Address} {byte : UInt8}
    (mem : (a, byte) ∈ writes c call) : Writable a call := by
  cases call <;> simp only [writes, List.not_mem_nil, Linux.Writes.patch, edits] at mem
  all_goals try contradiction
  case name =>
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨item, _, same⟩ := List.mem_map.mp left
      exact .inl ⟨item.1, (congrArg Prod.fst same).symm⟩
    · obtain ⟨item, _, same⟩ := List.mem_map.mp right
      exact .inr ⟨item.1, (congrArg Prod.fst same).symm⟩
  all_goals
    obtain ⟨item, _, same⟩ := List.mem_map.mp mem
    exact ⟨item.1, (congrArg Prod.fst same).symm⟩

theorem lastError_valid {q : Replies} (ready : Ready .windows e owner r q)
    {op : Operation} {err : UInt32} (available : pending q op = some err) :
    Discv5.ShellReceive.validError .windows err := by
  have extract {α : Type} {ok : α → Prop} {reply : Reply α}
      (valid : ValidReply .windows ok reply) (matchesError : errorOf reply = some err) :
      Discv5.ShellReceive.validError .windows err := by
    cases reply with
    | ok => contradiction
    | error code =>
      change some code = some err at matchesError
      cases matchesError
      exact valid
  cases op with
  | socket => exact extract ready.socket available
  | setOption => exact extract ready.dual available
  | ioctl => exact extract (ready.nonblocking rfl) available
  | bind => exact extract ready.bind available
  | name => exact extract ready.name available
  | startup | close | cleanup | lastError => contradiction

end Discv5.ShellOpen.Windows
