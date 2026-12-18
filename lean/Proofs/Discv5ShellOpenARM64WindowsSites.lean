import Proofs.Discv5ShellOpenARM64WindowsExecute

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows

private def byteOffset (i : Slot) : Address := BitVec.ofNat 64 (i.val * 4)

private theorem offset_unique : ∀ i j : Slot, byteOffset i = byteOffset j → i = j := by
  intro i j eq
  have h := congrArg BitVec.toNat eq
  simp only [byteOffset, BitVec.toNat_ofNat] at h
  apply Fin.ext
  omega

theorem pc_unique (base : Address) {i j : Slot} (same : pcAt base i = pcAt base j) : i = j :=
  offset_unique i j ((BitVec.add_right_inj base).mp same)

private theorem slot_before_sockaddr : ∀ i : Slot, byteOffset i ≠ -(480#64) := by decide +kernel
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
  exact (by decide +kernel : -(480#64) ≠ -(320#64)) ((BitVec.add_right_inj base).mp same)

private def thunkOffset (op : Operation) (i : Fin 3) := stub op 0 + BitVec.ofNat 64 (i.val * 4)

private theorem stub_pos (base : Address) (op : Operation) (i : Fin 3) :
    stubPC base op i = base + thunkOffset op i := by
  have add : stub op base = base + stub op 0 := by cases op <;> rfl
  rw [stubPC, add, BitVec.add_assoc]
  rfl

private theorem stub_range (op : Operation) : ∀ i : Fin 3,
    456 ≤ (thunkOffset op i).toNat ∧ (thunkOffset op i).toNat < 4096 := by
  cases op <;> decide +kernel

theorem stub_unique {base : Address} {op op' : Operation} {i j : Fin 3}
    (eq : stubPC base op i = stubPC base op' j) : op = op' ∧ i = j := by
  rw [stub_pos, stub_pos, BitVec.add_right_inj] at eq
  have distinct (a b : Operation) : ∀ x y : Fin 3,
      thunkOffset a x = thunkOffset b y → a = b ∧ x = y := by
    cases a <;> cases b <;> decide +kernel
  exact distinct _ _ _ _ eq

theorem slot_not_stub {base : Address} {i : Slot} {op : Operation} {j : Fin 3} :
    pcAt base i ≠ stubPC base op j := by
  intro eq
  rw [pcAt, stub_pos, BitVec.add_right_inj] at eq
  have lo := (stub_range op j).1
  rw [← eq, BitVec.toNat_ofNat] at lo
  omega

theorem stub_not_sockaddr {base : Address} {op : Operation} {j : Fin 3} :
    stubPC base op j ≠ sockaddrBase base := by
  intro eq
  rw [stub_pos, sockaddrBase, BitVec.sub_eq_add_neg, BitVec.add_right_inj] at eq
  have hi := (stub_range op j).2
  rw [eq] at hi
  contradiction

theorem stub_not_endpoint {base : Address} {op : Operation} {j : Fin 3} :
    stubPC base op j ≠ endpointBase base := by
  intro eq
  rw [stub_pos, endpointBase, BitVec.sub_eq_add_neg, BitVec.add_right_inj] at eq
  have hi := (stub_range op j).2
  rw [eq] at hi
  contradiction

variable {ep : Discv5.ShellSockaddr.UDPEndpoint} {s : State} {op : Operation}

theorem stub_member (s : State) (op : Operation) : stubRegion s op ∈ executableRegions s :=
  List.mem_append_right _ (List.mem_map.mpr ⟨op, imported op, rfl⟩)

theorem slot_not_api (e : Entry ep s) {i : Slot} : pcAt s.pc i ≠ api s op := by
  intro eq
  apply (e.targets op).2.2.2.1 (code s) (by simp [executableRegions])
  rw [← eq]
  exact Discv5.Bucket.ARM64.offset_in (e.regions (code s) (by simp [executableRegions]))
    (i := i.val * 4) (by change i.val * 4 < 456; omega)

theorem stub_not_api (e : Entry ep s) {other : Operation} {i : Fin 3} :
    stubPC s.pc other i ≠ api s op := by
  intro eq
  apply (e.targets op).2.2.2.1 (stubRegion s other) (stub_member s other)
  rw [← eq]
  exact Discv5.Bucket.ARM64.offset_in (e.regions (stubRegion s other) (by simp [stub_member]))
    (i := i.val * 4) (by change i.val * 4 < 12; omega)

theorem sockaddr_not_api (e : Entry ep s) : sockaddrBase s.pc ≠ api s op := by
  intro eq
  apply (e.targets op).2.2.2.1 (sockaddrCode s) (by simp [executableRegions])
  rw [← eq]
  exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (of_decide_eq_true rfl)⟩

theorem endpoint_not_api (e : Entry ep s) : endpointBase s.pc ≠ api s op := by
  intro eq
  apply (e.targets op).2.2.2.1 (endpointCode s) (by simp [executableRegions])
  rw [← eq]
  exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (of_decide_eq_true rfl)⟩

end Discv5.ShellOpen.ARM64.Windows
