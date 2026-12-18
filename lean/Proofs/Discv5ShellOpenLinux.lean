import Models.Discv5ShellOpenLinux
import Proofs.Discv5ShellOpenTransfer

namespace Discv5.ShellOpen.Linux

open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Linux (Word Socket)
open Discv5.ShellClose.Windows (ResourceState)
open Discv5.Baseline (Address)

variable {e : UDPEndpoint} {c : Exchange} {owner : Nat} {r : ResourceState}

theorem errorCase {err : UInt32} (valid : Discv5.ShellReceive.validError .linux err) :
    (-4095#64) ≤ -errorWord err ∧ -(-errorWord err) = errorWord err := by
  have range : 0 < err.toNat ∧ err.toNat ≤ 4095 := valid
  refine ⟨?_, BitVec.neg_neg⟩
  change 18446744073709547521 ≤ (-errorWord err).toNat
  rw [BitVec.toNat_neg]
  simp only [errorWord, BitVec.toNat_setWidth, UInt32.toNat_toBitVec]
  omega

theorem descriptorCase {h : Socket} (fresh : Fresh .linux r h) : h.fd < (-4095#64) := by
  have small := fresh.2.1 rfl
  rw [BitVec.lt_def]
  change h.fd.toNat < 18446744073709547521
  omega

theorem bind_projection (e : UDPEndpoint) (h : Socket) (q : Replies) :
    (.bind :: afterBind q : List Operation).map (effect e h q) =
      (bindSocket .linux e q h).effects := by
  cases eq : q.bind with
  | error err => simp [afterBind, eq, effect, bindSocket, rollback, issue, winsock, dropStartup, failure]
  | ok u =>
    cases u
    cases name : q.name <;>
      simp [afterBind, eq, name, effect, bindSocket, inspectName, rollback, issue, winsock,
        dropStartup, failure]

theorem acquired_projection (e : UDPEndpoint) (h : Socket) (q : Replies) :
    (afterAcquire e q).map (effect e h q) = (setFamily .linux e q h).effects := by
  unfold afterAcquire setFamily
  split
  · cases eq : q.dual with
    | error err => simp [effect, issue, rollback, dropStartup, winsock, failure, eq, v6only]
    | ok u =>
      cases u
      simp only [List.map_cons, issue, setMode, winsock, Bool.false_eq_true, ↓reduceIte]
      have head : effect e h q .setOption = .setOption h 41 26 0 4 (.ok ()) := by simp [effect, eq]
      rw [head]
      exact congrArg (List.cons (Effect.setOption h 41 26 0 4 (.ok ()))) (bind_projection e h q)
  · exact bind_projection e h q

theorem projection (e : UDPEndpoint) (q : Replies) :
    (schedule e q).map (effect e (allocated q) q) = (reference .linux e q).effects := by
  unfold schedule allocated reference
  cases eq : q.socket with
  | error err => simp [effect, acquire, issue, dropStartup, winsock, darwin, failure, eq]
  | ok h =>
    simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, acquire, issue, eq, List.map_cons]
    have head : effect e h q .socket = .socket (domain .linux e) 2 0 (.ok h) := by
      simp [effect, eq]
    rw [head, acquired_projection]

theorem nativeProof (nums : Numbers) (p : Scratch) (env : Available e owner r c) :
    Corresponds nums p e c (nativeTrace nums p e c) (reference .linux e c.replies).effects ∧
      Safe .linux e r .vacant 9 (reference .linux e c.replies) := by
  refine ⟨⟨allocated c.replies, schedule e c.replies, ?_, rfl, (projection e c.replies).symm⟩,
    referenceSafe env.ready⟩
  cases eq : c.replies.socket <;> simp [allocated, schedule, eq]

theorem bounded (e : UDPEndpoint) (q : Replies) :
    (schedule e q).length ≤ 5 ∧ (schedule e q).Nodup := by
  unfold schedule
  cases q.socket with
  | error _ => exact of_decide_eq_true rfl
  | ok _ =>
    unfold afterAcquire afterBind
    by_cases v6 : family e = 6 <;> simp only [v6, ↓reduceIte] <;>
      cases q.dual <;> cases q.bind <;> cases q.name <;> exact of_decide_eq_true rfl

theorem writesInside (c : Exchange) (p : Scratch) (op : Operation)
    {address : Address} {byte : UInt8} (mem : (address, byte) ∈ (changes c op).patch p) :
    op = .name ∧
      ((∃ i : Fin 128, address = p.address + BitVec.ofNat 64 i.val) ∨
        (∃ i : Fin 4, address = p.length + BitVec.ofNat 64 i.val)) := by
  cases op <;> simp only [changes, Writes.none, Writes.patch, List.map_nil, List.append_nil,
    List.not_mem_nil] at mem
  all_goals try contradiction
  refine ⟨rfl, ?_⟩
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨item, _, same⟩ := List.mem_map.mp left
    exact .inl ⟨item.1, (congrArg Prod.fst same).symm⟩
  · obtain ⟨item, _, same⟩ := List.mem_map.mp right
    exact .inr ⟨item.1, (congrArg Prod.fst same).symm⟩

end Discv5.ShellOpen.Linux
