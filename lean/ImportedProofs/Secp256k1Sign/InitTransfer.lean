import ImportedProofs.Secp256k1Sign.InitPublish
import Reference.Discv5Zero

namespace Discv5.Init

open RecordBuild.Change (ReadByte window Same StateBytes)
open Discv5.Baseline (Address)

structure Transfer (n : Nat) (physical : Address → Address) (before after : ReadByte)
    (dst src : Address) : Prop where
  bytes : ∀ i < n, window after dst i = window before src i
  frame : ∀ a, (∀ j < n, physical a ≠ physical (dst + BitVec.ofNat 64 j)) →
    after a = before a

structure Cleared (n : Nat) (physical : Address → Address) (before after : ReadByte)
    (dst : Address) : Prop where
  zero : ∀ i < n, window after dst i = 0
  frame : ∀ a, (∀ j < n, physical a ≠ physical (dst + BitVec.ofNat 64 j)) →
    after a = before a

variable {n : Nat} {physical : Address → Address} {before after : ReadByte} {dst src : Address}

theorem offset_bounds (fit : dst.toNat + n ≤ 2^64) {i : Nat} (hi : i < n) :
    dst.toNat ≤ (dst + BitVec.ofNat 64 i).toNat ∧
      (dst + BitVec.ofNat 64 i).toNat < dst.toNat + n := by
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Cleared.of_result (fit : dst.toNat + n ≤ 2^64)
    (result : ∀ a, after a = Zero.reference before dst n a) : Cleared n id before after dst := by
  constructor
  · intro i hi
    change after _ = _
    rw [result,Zero.reference,if_pos (offset_bounds fit hi)]
  · intro a away
    rw [result,Zero.reference,if_neg]
    rintro ⟨lo,hi⟩
    apply away (a.toNat - dst.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    simp only [id,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show a.toNat - dst.toNat < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem Transfer.secret {c : Config} (h : Transfer 32 physical before after dst src)
    (config : ∀ i < 152, window before src i = c.byte i) :
    ∀ i < 32, window after dst i = octet c.key.toArray i := by
  intro i hi
  rw [h.bytes i hi,config i (by omega),Config.byte,if_pos hi]

theorem Cleared.publish {c : Config} {scratch : StateBytes} {rc : Address} {initial : ReadByte}
    (clear : Cleared 243296 physical before after (dst + 2096))
    (apart : ∀ i < 2096, ∀ j < 243296,
      physical (dst + BitVec.ofNat 64 i) ≠ physical (dst + 2096 + BitVec.ofNat 64 j))
    (copy : Same (window before dst) scratch) (build : Built c rc scratch) (ok : rc = 0) :
    Effect c 0 (window initial dst) (window after dst) := by
  apply build.publish ok
  · intro i hi
    exact (clear.frame _ (apart i hi)).trans (copy i hi)
  · intro i lo hi
    unfold stateSize at hi
    unfold prefixSize at lo
    have h := clear.zero (i-2096) (by omega)
    simp only [window,BitVec.add_assoc,show (2096 : Address) = 2096#64 from rfl,
      ← BitVec.ofNat_add,show 2096+(i-2096) = i by omega] at h
    exact h

end Discv5.Init
