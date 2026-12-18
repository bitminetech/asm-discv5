import Proofs.Discv5ShellOpenARM64MacOSExecute

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS

private def byteOffset (i : Slot) : Address := BitVec.ofNat 64 (i.val * 4)

private theorem offset_unique : ∀ i j : Slot, byteOffset i = byteOffset j → i = j := by
  intro i j eq
  have h := congrArg BitVec.toNat eq
  simp only [byteOffset, BitVec.toNat_ofNat] at h
  apply Fin.ext
  omega

theorem pc_unique (base : Address) {i j : Slot} (same : pcAt base i = pcAt base j) : i = j :=
  offset_unique i j ((BitVec.add_right_inj base).mp same)

private theorem slot_before_sockaddr : ∀ i : Slot, byteOffset i ≠ -(496#64) := by decide +kernel
private theorem before_endpoint : ∀ i : Slot, byteOffset i ≠ -(320#64) := by decide +kernel

theorem slot_not_sockaddr {base : Address} {i : Slot} : pcAt base i ≠ sockaddrBase base := by
  intro same
  rw [sockaddrBase, BitVec.sub_eq_add_neg] at same
  exact slot_before_sockaddr i ((BitVec.add_right_inj base).mp same)

theorem slot_not_endpoint {base : Address} {i : Slot} : pcAt base i ≠ endpointBase base := by
  intro same
  rw [endpointBase, BitVec.sub_eq_add_neg] at same
  exact before_endpoint i ((BitVec.add_right_inj base).mp same)

theorem sockaddr_not_endpoint {base : Address} : sockaddrBase base ≠ endpointBase base := by
  intro same
  rw [sockaddrBase, endpointBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at same
  exact (by decide +kernel : -(496#64) ≠ -(320#64)) ((BitVec.add_right_inj base).mp same)

private def stubOffset (op : Operation) := (route .pinned op).stub - linkBase .pinned

private theorem stub_range (op : Operation) :
    320 ≤ (stubOffset op).toNat ∧ (stubOffset op).toNat < 32768 := by
  cases op <;> decide +kernel

theorem stub_unique {base : Address} {op other : Operation}
    (eq : stub base op = stub base other) : op = other := by
  have same : stubOffset op = stubOffset other := (BitVec.add_right_inj base).mp eq
  have distinct (a b : Operation) : stubOffset a = stubOffset b → a = b := by
    cases a <;> cases b <;> decide +kernel
  exact distinct _ _ same

theorem slot_not_stub {base : Address} {i : Slot} {op : Operation} :
    pcAt base i ≠ stub base op := by
  intro eq
  have lo := (stub_range op).1
  change base + BitVec.ofNat 64 (i.val * 4) = base + stubOffset op at eq
  rw [← (BitVec.add_right_inj base).mp eq, BitVec.toNat_ofNat] at lo
  omega

theorem stub_not_sockaddr {base : Address} {op : Operation} :
    stub base op ≠ sockaddrBase base := by
  intro eq
  rw [sockaddrBase, BitVec.sub_eq_add_neg] at eq
  have val : stubOffset op = -496#64 := (BitVec.add_right_inj base).mp eq
  have hi := (stub_range op).2
  rw [val] at hi
  contradiction

theorem stub_not_endpoint {base : Address} {op : Operation} :
    stub base op ≠ endpointBase base := by
  intro eq
  rw [endpointBase, BitVec.sub_eq_add_neg] at eq
  have val : stubOffset op = -320#64 := (BitVec.add_right_inj base).mp eq
  have hi := (stub_range op).2
  rw [val] at hi
  contradiction

variable [host : Host]

theorem LoaderRun.unique {owner s t u n events other}
    (left : LoaderRun owner n s events t) (right : LoaderRun owner n s other u) :
    t = u ∧ events = other := by
  induction left generalizing other u with
  | done => cases right; exact ⟨rfl, rfl⟩
  | next i _ _ _ fetch _ _ step _ ih =>
    cases right with
    | next j _ _ _ fetch' _ _ step' rest =>
      obtain rfl := Option.some.inj (fetch.symm.trans fetch')
      rw [step] at step'
      obtain rfl := step'
      have same := ih rest
      exact ⟨same.1, by rw [same.2]⟩

theorem Dispatch.unique {owner c op s t u events other}
    (left : Dispatch owner c op s events t) (right : Dispatch owner c op s other u) :
    t = u ∧ events = other := by
  cases left with
  | bound ready run =>
    cases right with
    | bound _ run' => exact run.unique run'
    | lazy pending => simp [ready] at pending
  | lazy pending run attach =>
    cases right with
    | bound ready => simp [ready] at pending
    | lazy _ run' =>
      obtain ⟨rfl,rfl⟩ := run.unique run'
      exact ⟨rfl, rfl⟩

end Discv5.ShellOpen.ARM64.MacOS
