import ImportedProofs.Secp256k1Sign.DatagramDelivery

namespace Discv5.OnDatagram

open Arm64 (Memory)
open Crypto.Baseline (Region)
open RecordBuild.Change (window)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

def retained (b : Buffers) (p : Word) :=
  ∃ j : Nat, p = b.scratch + BitVec.ofNat 64 j ∧
    ((32 ≤ j ∧ j < 64) ∨ (8080 ≤ j ∧ j < 9384))

structure DecodeSpace (b : Buffers) (stack : Region) : Prop where
  valid : (⟨b.scratch,65536⟩ : Region).Valid
  separate : (⟨b.scratch,65536⟩ : Region).Disjoint stack

variable {m n : Memory} {b : Buffers} {i : Input} {stack : Region}

theorem DecodeSpace.outside (space : DecodeSpace b stack) (p : Word) (saved : retained b p) :
    ¬ ((⟨b.scratch+136,1064⟩ : Region).Contains p ∨ stack.Contains p) := by
  obtain ⟨j,rfl,lo⟩ := saved
  have ok : b.scratch.toNat + 65536 ≤ 2^64 := space.valid
  have pos : (b.scratch + BitVec.ofNat 64 j).toNat = b.scratch.toNat + j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have head : (b.scratch + 136).toNat = b.scratch.toNat + 136 := by
    rw [BitVec.toNat_add]
    change (b.scratch.toNat + 136) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  rintro (inHeader | inStack)
  · simp only [Region.Contains,pos,head] at inHeader
    omega
  · exact space.separate _ ⟨by simp only [Region.Contains,pos]; omega,inStack⟩

theorem Stored.transfer (data : Stored b i m) (valid : i.Valid)
    (preserve : ∀ p, retained b p → n.read8 p = m.read8 p) : Stored b i n := by
  apply data.preserved
  · intro j hj
    apply preserve
    exact ⟨32+j,by rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl,.inl (by omega)⟩
  · intro j hj
    have fit := valid.2
    apply preserve
    exact ⟨8080+j,by rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl,.inr (by omega)⟩

end Discv5.OnDatagram
