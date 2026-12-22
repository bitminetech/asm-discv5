import ImportedProofs.Secp256k1Sign.WhoEmptyMemoryARM64

namespace Discv5.OnWhoareyou.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside writeWords_perm)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

set_option maxRecDepth 54000
set_option maxHeartbeats 5200000

open Discv5.RequestFind.ARM64 (ImageLoaded Site sitePC)

theorem code_word (q : Address) (low : 1048576 ≤ q.toNat) (hi : q.toNat ≤ 2100000) :
    entered.mem.canExec q 4 = true ∧ entered.mem.read32 q = ram.read32 q := by
  have range (a : Address) (h : a.toNat < 4) :
      1048576 ≤ (q + a).toNat ∧ 96 ≤ (q + a - 917504).toNat := by
    have pos : 1048576 ≤ (q + a).toNat := by
      rw [BitVec.toNat_add_of_lt (by omega)]; omega
    refine ⟨pos,?_⟩
    rw [BitVec.toNat_sub_of_le (by change 917504 ≤ (q + a).toNat; omega)]
    change 96 ≤ (q + a).toNat - 917504
    omega
  constructor
  · apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j hj
    rw [perm]
    exact decide_eq_true (range (BitVec.ofNat 64 j) (lt_of_le_of_lt (Nat.mod_le _ _) hj)).1
  · have octet (a : Address) (h : a.toNat < 4) :
        entered.mem.read8 (q+a) = ram.read8 (q+a) := read _ (range a h).2
    simp only [Memory.read32,octet 0#64 (by decide),octet 1#64 (by decide),
      octet 2#64 (by decide),octet 3#64 (by decide)]

theorem lookup_loaded : ImageLoaded 2088448 entered.mem := by
  have words : ∀ j : Fin 36, let q := sitePC 2088448 j
      q.toNat % 4 = 0 ∧ 1048576 ≤ q.toNat ∧ q.toNat ≤ 2100000 ∧
      ram.read32 q = RequestFind.Image.arm64[j.val]! := by decide +kernel
  intro i
  obtain ⟨align,low,high,word⟩ := words i
  obtain ⟨exec,eq⟩ := code_word _ low high
  exact ⟨align,exec,eq.trans word⟩

theorem compare_loaded : Model.ByteEqual.ARM64.ImageLoaded 2081072 entered.mem := by
  have words : ∀ j : Fin 11, let q := 2081072#64 + BitVec.ofNat 64 (4 * j.val)
      q.toNat % 4 = 0 ∧ 1048576 ≤ q.toNat ∧ q.toNat ≤ 2100000 ∧
      ram.read32 q = Model.ByteEqual.Image.arm64Words[j.val]! := by decide +kernel
  intro i hi
  obtain ⟨align,low,high,word⟩ := words ⟨i,hi⟩
  obtain ⟨exec,eq⟩ := code_word _ low high
  exact ⟨align,exec,eq.trans word⟩

end Discv5.OnWhoareyou.ARM64.Example
