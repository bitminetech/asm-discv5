import Models.Discv5NodeRemoveRISCV64Replay
import Proofs.Discv5NodeRemoveRISCV64

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine)

private def lowBits : Encoding → BitVec 16
  | .compressed bits => bits
  | .base bits => bits.setWidth 16

theorem address_offset (base : Address) (offset delta : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 delta =
      base + BitVec.ofNat 64 (offset + delta) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem region_contains_offset (region : Region) (valid : region.Valid) (i : Nat)
    (inside : i < region.size) : region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  have atByte : region.base.toNat + i < 2 ^ 64 := by omega
  have offset : i < 2 ^ 64 := by omega
  have address : (region.base + BitVec.ofNat 64 i).toNat = region.base.toNat + i := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt atByte]
  change region.base.toNat ≤ _ ∧ _ < region.base.toNat + region.size
  rw [address]
  omega

theorem code_span (base : Address) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (offset width : Nat) (bound : offset + width ≤ executableExtent) :
    Span ⟨base, executableExtent⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < executableExtent by omega)

theorem site_bounds {site : Site} (listed : site ∈ sites) :
    (site.offset % 4 = 0 → site.offset + 4 ≤ executableExtent) ∧ site.offset % 2 = 0 ∧
      site.offset + 2 ≤ linkedBytes.length := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem site_base_bound {site : Site} (listed : site ∈ sites) {word : BitVec 32}
    (baseForm : site.encoding = .base word) : site.offset + 4 ≤ executableExtent := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases baseForm <;> decide +kernel

theorem relative_word_aligned (base : Address) (offset : Nat)
    (baseAligned : base.toNat % 4 = 0)
    (aligned : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 offset)) 4 = true) :
    offset % 4 = 0 := by
  rw [word_aligned_of_toNat, decide_eq_true_eq] at aligned
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at aligned
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), baseAligned, Nat.zero_add,
    Nat.mod_mod] at aligned
  exact aligned

private theorem lower_linked {site : Site} (listed : site ∈ sites) :
    BitVec.append linkedBytes[site.offset + 1]! linkedBytes[site.offset]! = lowBits site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem upper_linked {site : Site} (listed : site ∈ sites) {word : BitVec 32}
    (baseForm : site.encoding = .base word) :
    site.offset + 4 ≤ linkedBytes.length ∧
      BitVec.append (BitVec.append linkedBytes[site.offset + 3]! linkedBytes[site.offset + 2]!)
        (lowBits site.encoding) = word := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases baseForm <;> decide +kernel

theorem aligned_offset (base : Address) (baseEven : base.toNat % 2 = 0)
    (offset : Nat) (offsetEven : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), baseEven, offsetEven]

private theorem fetched_width {site : Site} (listed : site ∈ sites) (upper : BitVec 16)
    (word : ∀ bits, site.encoding = .base bits → BitVec.append upper (lowBits site.encoding) = bits) :
    (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) = fetchResult site.encoding := by
  cases shape : site.encoding with
  | compressed bits =>
    have kind : isRVC bits = true := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    simp [fetchResult, lowBits, kind]
  | base bits =>
    have kind : isRVC (bits.setWidth 16) = false := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    have full := word bits shape
    rw [shape] at full
    simp [fetchResult, lowBits, kind, lowBits] at full ⊢
    exact full

private theorem fetch_packet {mapping : LinuxMapping} (s : Machine) (address : Address)
    (half : BitVec 16) (atPC : s.regs.get? .PC = some address)
    (aligned : Sail.BitVec.access address 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (word : is_aligned_vaddr (.Virtaddr address) 4 = true → OrdinaryRead mapping s address 4 (.InstructionFetch ()))
    (low : is_aligned_vaddr (.Virtaddr address) 4 = false → OrdinaryRead mapping s address 2 (.InstructionFetch ()))
    (upper : is_aligned_vaddr (.Virtaddr address) 4 = false → isRVC half = false →
      OrdinaryRead mapping s (address + 2#64) 2 (.InstructionFetch ()))
    (encodedHalf : mappedBytes mapping address 2 = half) :
    (fetch ()).run s = .ok
      (if isRVC half then .F_RVC half else .F_Base (BitVec.append (mappedBytes mapping (address + 2#64) 2) half)) s := by
  apply fetch_from_granules s address half (mappedBytes mapping (address + 2#64) 2)
    atPC aligned compressed
  · intro h
    have loaded := fetch_bytes_from_RAM address (word h)
    rwa [mappedBytes_four, encodedHalf] at loaded
  · intro h
    have loaded := fetch_bytes_from_RAM address (low h)
    rwa [encodedHalf] at loaded
  · intro h shape
    exact fetch_bytes_from_RAM address (upper h shape)

set_option maxHeartbeats 2000000 in
/-- Construct the exact live Sail fetch from the reviewed bytes and the ordinary
RAM grants. Every fetched granule fits in the 112-byte executable grant when the entry is four-byte aligned. The aligned
compressed return consumes two linked bytes and fetches four. -/
theorem fetch_site {mapping : LinuxMapping} {s : Machine} {base : Address}
    (boundary : FetchLease mapping s base)
    (image : ImageMapped mapping base) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (baseAligned : base.toNat % 4 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    {site : Site} (listed : site ∈ sites) (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run s = .ok (fetchResult site.encoding) s := by
  let address := base + BitVec.ofNat 64 site.offset
  let upper := mappedBytes mapping (address + 2#64) 2
  obtain ⟨finishes, offsetEven, lowBound⟩ := site_bounds listed
  have baseEven : base.toNat % 2 = 0 := by omega
  have aligned := aligned_offset base baseEven site.offset offsetEven
  have low : mappedBytes mapping address 2 = lowBits site.encoding := by
    rw [mappedBytes_two]
    change BitVec.append (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 1))
      (mapping.byteAt (base + BitVec.ofNat 64 site.offset)) = lowBits site.encoding
    rw [address_offset, image _ (by omega), image _ (by omega)]
    exact lower_linked listed
  have full (bits : BitVec 32) (shape : site.encoding = .base bits) :
      BitVec.append upper (lowBits site.encoding) = bits := by
    obtain ⟨bound, value⟩ := upper_linked listed shape
    unfold upper
    rw [mappedBytes_two]
    change BitVec.append
      (BitVec.append
        (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2 + BitVec.ofNat 64 1))
        (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2)))
      (lowBits site.encoding) = bits
    simp only [address_offset]
    rw [image (site.offset + 3) (by omega), image (site.offset + 2) (by omega)]
    exact value
  have word (alignedWord : is_aligned_vaddr (.Virtaddr address) 4 = true) :
      OrdinaryRead mapping s address 4 (.InstructionFetch ()) := by
    have offsetAligned := relative_word_aligned base site.offset baseAligned alignedWord
    exact boundary address 4 (.inr rfl) (code_span base valid site.offset 4 (finishes offsetAligned))
  have lower (_ : is_aligned_vaddr (.Virtaddr address) 4 = false) :
      OrdinaryRead mapping s address 2 (.InstructionFetch ()) :=
    boundary address 2 (.inl rfl) (code_span base valid site.offset 2 (by
      have fits : linkedBytes.length ≤ executableExtent := by decide +kernel
      omega))
  have higher (_ : is_aligned_vaddr (.Virtaddr address) 4 = false)
      (notCompressed : isRVC (lowBits site.encoding) = false) :
      OrdinaryRead mapping s (address + 2#64) 2 (.InstructionFetch ()) := by
    have fullSpan : site.offset + 4 ≤ executableExtent := by
      cases shape : site.encoding with
      | compressed bits =>
        simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases shape <;> contradiction
      | base bits => exact site_base_bound listed shape
    apply boundary _ 2 (.inl rfl)
    change Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span base valid _ _ (by omega)
  have fetched := fetch_packet s address (lowBits site.encoding) atPC aligned compressed
    word lower higher low
  have decoded := fetched_width listed upper full
  change (fetch ()).run s =
    .ok (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) s at fetched
  rw [decoded] at fetched
  exact fetched

end Discv5.Model.NodeRemove.RISCV64
