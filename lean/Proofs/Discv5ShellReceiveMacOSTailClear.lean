import Reference.Discv5ShellReceive

namespace Discv5.ShellReceive.MacOS

open Discv5.ShellReceive (eventCapacity)

/-- The sender writes padding only in the part of the event following
the copied payload. This condition ignores the bytes of the payload. -/
def TailClear (watch : BitVec 64 → Prop) (event : BitVec 64) (len : Nat) :=
  ∀ a, watch a → ∀ i < eventCapacity, 56 + len ≤ i → event + BitVec.ofNat 64 i ≠ a

/-- The secret range includes only bytes actually transferred. -/
def PrivatePayload (event : BitVec 64) (len : Nat) (a : BitVec 64) :=
  ∃ i < eventCapacity, 56 ≤ i ∧ i < 56 + len ∧ event + BitVec.ofNat 64 i = a

theorem private_tail (event : BitVec 64) (len : Nat) :
    TailClear (PrivatePayload event len) event len := by
  rintro _ ⟨j,hj,_,before,rfl⟩ i hi past same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj event).mp same)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
  unfold eventCapacity at hi hj
  omega

theorem private_header {event a : BitVec 64} {len : Nat} (h : PrivatePayload event len a) :
    ∀ i < 56, event + BitVec.ofNat 64 i ≠ a := by
  obtain ⟨j,hj,lo,_,rfl⟩ := h
  intro i hi same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj event).mp same)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
  unfold eventCapacity at hj
  omega

end Discv5.ShellReceive.MacOS
