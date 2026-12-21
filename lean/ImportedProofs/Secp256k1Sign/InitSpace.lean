import ImportedProofs.Secp256k1Sign.InitKeySpace

namespace Discv5.Init

open Discv5.Baseline (Address)
open Crypto.Baseline (Region)

structure Workspace (sp : Address) (delta depth : Nat) : Prop where
  low : depth ≤ sp.toNat
  high : sp.toNat + delta + 2096 ≤ 2^64

variable {sp : Address} {delta depth : Nat}

theorem Workspace.outside (h : Workspace sp delta depth) {k size : Nat}
    (fits : size ≤ k) (room : k ≤ depth) {i : Nat} (hi : i < 2096) :
    ¬ (⟨sp - BitVec.ofNat 64 k,size⟩ : Region).Contains
      (sp + BitVec.ofNat 64 delta + BitVec.ofNat 64 i) := by
  obtain ⟨low,high⟩ := h
  dsimp only [Region.Contains]
  have sub : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem Workspace.below (h : Workspace sp delta depth) {k size : Nat}
    (fits : k + size ≤ delta) {i : Nat} (hi : i < 2096) :
    ¬ (⟨sp + BitVec.ofNat 64 k,size⟩ : Region).Contains
      (sp + BitVec.ofNat 64 delta + BitVec.ofNat 64 i) := by
  have high := h.high
  simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem Workspace.away (h : Workspace sp delta depth) {k size : Nat}
    (fits : k + size ≤ 2096) {i : Nat} (hi : i < 2096) (off : i < k ∨ k + size ≤ i) :
    ¬ (⟨sp + BitVec.ofNat 64 delta + BitVec.ofNat 64 k,size⟩ : Region).Contains
      (sp + BitVec.ofNat 64 delta + BitVec.ofNat 64 i) := by
  have high := h.high
  simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Workspace.off_link (h : Workspace sp delta depth) (dk : 8 ≤ depth)
    (i : Nat) (hi : i < 2096) :
    8 ≤ (sp + BitVec.ofNat 64 delta + BitVec.ofNat 64 i - (sp - 8#64)).toNat := by
  obtain ⟨low,high⟩ := h
  have a : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have b : (BitVec.ofNat 64 delta).toNat = delta := Nat.mod_eq_of_lt (by omega)
  bv_omega

end Discv5.Init
