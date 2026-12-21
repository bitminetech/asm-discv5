import ImportedProofs.Secp256k1Sign.InitTransfer

namespace Discv5.Init

open Discv5.RecordBuild.Change (ReadByte Same StateBytes window)
open Discv5.Baseline (Address)

variable {c : Config} {dst src : Address} {physical : Address → Address}
    {before after : ReadByte} {bytes moved : StateBytes}

theorem Built.relocate (h : Built c 0 bytes) (copy : Same moved bytes) : Built c 0 moved := by
  refine ⟨h.status,fun ok => ?_,h.failure⟩
  obtain ⟨n,good,data⟩ := h.success ok
  exact ⟨n,good,fun i hi => (copy i hi).trans (data i hi)⟩

theorem Transfer.commit (h : Built c 0 bytes)
    (keep : Same (window before src) bytes)
    (copy : Transfer 2096 physical before after dst src)
    (view : Same moved (window after dst)) : Built c 0 moved :=
  h.relocate fun i hi => (view i hi).trans ((copy.bytes i hi).trans (keep i hi))

def ApartTail (physical : Address → Address) (dst : Address) :=
  ∀ i < 2096, ∀ j < 243296,
    physical (dst + BitVec.ofNat 64 i) ≠ physical (dst + 2096 + BitVec.ofNat 64 j)

theorem apart_tail (dst : Address) : ApartTail id dst := by
  intro i hi j hj eq
  have a : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have b : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  simp only [id] at eq
  bv_omega

theorem Cleared.complete {initial final : StateBytes}
    (h : Built c 0 bytes) (keep : Same (window before dst) bytes)
    (clear : Cleared 243296 physical before after (dst + 2096))
    (apart : ApartTail physical dst)
    (view : ∀ i < stateSize, final i = window after dst i) : Effect c 0 initial final := by
  have effect := clear.publish (initial := before) apart keep h rfl
  have same : output c initial = output c (window before dst) := by
    obtain ⟨n,answer,_⟩ := h.success rfl
    simp only [output,answer]
  refine ⟨h.status,?_,fun bad => (bad rfl).elim⟩
  rw [same]
  exact fun i hi => (view i hi).trans (effect.result i hi)

end Discv5.Init
