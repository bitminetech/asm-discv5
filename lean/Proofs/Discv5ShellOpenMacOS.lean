import Models.Discv5ShellOpenMacOS
import Proofs.Discv5ShellOpenTransfer

namespace Discv5.ShellOpen.MacOS

open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Linux (Word Socket closed)
open Discv5.ShellClose.Windows (Completion ResourceState)
open Discv5.ShellEndpoint (Sockaddr)
open Discv5.Baseline (Address)

variable {e : UDPEndpoint} {owner : Nat} {r : ResourceState} {c : Exchange}

open Discv5.ShellOpen.Linux (allocated)

theorem bind_projection (e : UDPEndpoint) (h : Socket) (q : Replies) :
    (.bind :: afterBind q : List Operation).map (effect e h q) =
      (bindSocket .macos e q h).effects := by
  cases eq : q.bind with
  | error err => simp [afterBind, eq, effect, bindSocket, rollback, issue, winsock, dropStartup, failure]
  | ok u =>
    cases u
    cases name : q.name <;>
      simp [afterBind, eq, name, effect, bindSocket, inspectName, rollback, issue, winsock,
        dropStartup, failure]

theorem acquired_projection (e : UDPEndpoint) (h : Socket) (q : Replies) :
    (afterAcquire e q).map (effect e h q) = (setFamily .macos e q h).effects := by
  unfold afterAcquire setFamily
  split
  · cases eq : q.dual with
    | error err => simp [effect, issue, rollback, dropStartup, winsock, failure, eq, v6only]
    | ok u =>
      cases u
      simp only [List.map_cons, issue, setMode, winsock, Bool.false_eq_true, ↓reduceIte]
      have head : effect e h q .setOption = .setOption h 41 27 0 4 (.ok ()) := by simp [effect, eq]
      rw [head]
      exact congrArg (List.cons (Effect.setOption h 41 27 0 4 (.ok ()))) (bind_projection e h q)
  · exact bind_projection e h q

theorem projection (e : UDPEndpoint) (q : Replies) :
    (schedule e q).map (effect e (allocated q) q) = (reference .macos e q).effects := by
  unfold schedule allocated reference
  cases eq : q.socket with
  | error err => simp [effect, acquire, issue, dropStartup, winsock, darwin, failure, eq]
  | ok h =>
    simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, acquire, issue, eq, List.map_cons]
    have head : effect e h q .socket = .socket (domain .macos e) 2 0 (.ok h) := by
      simp [effect, eq]
    rw [head, acquired_projection]
    rfl

theorem nativeProof (p : Scratch) (env : Ready .macos e owner r c.replies) :
    Corresponds p e c (nativeTrace p e c) (reference .macos e c.replies).effects ∧
      Safe .macos e r .vacant 9 (reference .macos e c.replies) := by
  refine ⟨⟨allocated c.replies, schedule e c.replies, ?_, rfl, (projection e c.replies).symm⟩,
    referenceSafe env⟩
  cases eq : c.replies.socket <;> simp [allocated, schedule, eq]

theorem bounded (e : UDPEndpoint) (q : Replies) :
    (schedule e q).length ≤ 6 ∧ (schedule e q).Nodup := by
  unfold schedule
  cases q.socket with
  | error _ => exact of_decide_eq_true rfl
  | ok _ =>
    unfold afterAcquire afterBind
    by_cases v6 : family e = 6 <;> simp only [v6, ↓reduceIte] <;>
      cases q.dual <;> cases q.bind <;> cases q.name <;> exact of_decide_eq_true rfl

theorem writesInside (c : Exchange) (call : Call)
    {address : Address} {byte : UInt8} (mem : (address, byte) ∈ writes c call) :
    ∃ fd p q size, call = .name fd p q size ∧
      ((∃ i : Fin 128, address = p + BitVec.ofNat 64 i.val) ∨
        (∃ i : Fin 4, address = q + BitVec.ofNat 64 i.val)) := by
  cases call <;> simp only [writes, List.not_mem_nil] at mem
  all_goals try contradiction
  refine ⟨_, _, _, _, rfl, ?_⟩
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨item, _, same⟩ := List.mem_map.mp left
    exact .inl ⟨item.1, (congrArg Prod.fst same).symm⟩
  · obtain ⟨item, _, same⟩ := List.mem_map.mp right
    exact .inr ⟨item.1, (congrArg Prod.fst same).symm⟩

theorem errno_failure {op : Operation} {err : UInt32} (h : failureCode c.replies op = some err) :
    errno c op = err.toBitVec := by rw [errno, h]

theorem descriptor {h : Socket} (fresh : Fresh .macos r h) :
    (h.fd.truncate 32).getLsbD 31 = false ∧ (h.fd.truncate 32).signExtend 64 = h.fd := by
  have small := fresh.2.1 rfl
  have low : (h.fd.truncate 32).toNat = h.fd.toNat := by
    rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have sign : (h.fd.truncate 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, low]; omega
  refine ⟨sign, ?_⟩
  rw [BitVec.signExtend_eq_setWidth_of_msb_false sign]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, low, Nat.mod_eq_of_lt h.fd.isLt]

end Discv5.ShellOpen.MacOS
