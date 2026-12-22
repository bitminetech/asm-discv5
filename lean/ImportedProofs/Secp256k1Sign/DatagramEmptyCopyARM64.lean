import ImportedProofs.Secp256k1Sign.DatagramEmptyResidentARM64

namespace Discv5.OnDatagram.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

open Discv5.Copy.ARM64 (Within ImageLoaded continuation size source destination)

variable {m : Memory} {s : State}

theorem Resident.copy_image (h : Resident m) : ImageLoaded 0x23e100 m := by
  have words : ∀ j : Fin 12, let q := 0x23e100#64 + BitVec.ofNat 64 (4 * j.val)
      q.toNat % 4 = 0 ∧ 1048576 ≤ q.toNat ∧ q.toNat ≤ 3145728 ∧
      ram.read32 q = Copy.ARM64.words[j.val]! := by decide +kernel
  intro j
  obtain ⟨align,low,high,word⟩ := words j
  refine ⟨align,h.exec low high,Eq.trans ?_ word⟩
  let q := 0x23e100#64 + BitVec.ofNat 64 (4*j.val)
  have octet (a : Address) (small : a.toNat < 4) :
      m.read8 (q+a) = ram.read8 (q+a) := by
    apply read8_of_cell
    apply h.code
    change q.toNat ≤ 3145728 at high
    change 1048576 ≤ q.toNat at low
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  change m.read32 q = ram.read32 q
  simp only [Memory.read32,octet 0#64 (by decide),octet 1#64 (by decide),
    octet 2#64 (by decide),octet 3#64 (by decide)]

theorem within_range {b a : Address} {n : Nat} (fit : b.toNat + n ≤ 2^64)
    (inside : Within b n a) : b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨j,hj,rfl⟩ := inside
  rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Resident.entry (h : Resident s.mem) (pc : s.pc = 0x23e100)
    (live : s.status = .Running) (sp : s.sp = 0xe0000)
    (back : 0x242510 ≤ (continuation s).toNat ∧ (continuation s).toNat ≤ 0x242604 ∧
      (continuation s).toNat % 4 = 0)
    (src : 0x90000 ≤ (Copy.ARM64.source s).toNat ∧ (Copy.ARM64.source s).toNat + size s ≤ 0x90038)
    (dst : (destination s).toNat + size s ≤ 0x70000) : Entry s := by
  have code : s.pc.toNat + 48 ≤ 2^64 := by rw [pc]; decide
  have place : 1048576 ≤ s.pc.toNat ∧ s.pc.toNat + 48 ≤ 0x242510 := by rw [pc]; decide
  have bounds : (destination s).toNat + size s ≤ 2^64 := by omega
  have readable : (Copy.ARM64.source s).toNat + size s ≤ 2^64 := by omega
  refine ⟨⟨⟨pc.symm ▸ h.copy_image,live,?_⟩,rfl,h.write (by change (destination s).toNat + size s ≤ _; omega),
    h.read _ _,?_,?_⟩,code,readable,bounds,by rw [sp]; decide,back.2.2,h.exec (by omega) (by omega)⟩
  · intro hit
    have := within_range code hit
    omega
  · intro q hit
    exact not_in_data (show (destination s).toNat + size s ≤ 1048576 by omega)
      (le_trans place.1 (within_range code hit).1)
  · intro q hit bad
    have a := within_range readable hit
    have b := within_range bounds bad
    omega

end Discv5.OnDatagram.ARM64.Example
