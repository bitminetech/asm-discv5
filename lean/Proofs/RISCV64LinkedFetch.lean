import Proofs.RISCV64LinuxRAM
import Models.Discv5LoadBERISCV64Replay

namespace Discv5.RISCV64.LinkedFetch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine granulesAt)

def lowBits : Encoding → BitVec 16
  | .compressed half => half
  | .base word => word.setWidth 16

def ValidSite (image : List (BitVec 8)) (extent : Nat) (site : Site) : Prop :=
  site.offset + 2 ≤ image.length ∧ site.offset + 2 ≤ extent ∧ site.offset % 2 = 0 ∧
  ((site.offset % 4 = 0 ∨ site.encoding.width = 4) → site.offset + 4 ≤ extent) ∧
  BitVec.append image[site.offset + 1]! image[site.offset]! = lowBits site.encoding ∧
  match site.encoding with
  | .compressed half => isRVC half = true
  | .base word => isRVC (word.setWidth 16) = false ∧ site.offset + 4 ≤ image.length ∧
      BitVec.append (BitVec.append image[site.offset + 3]! image[site.offset + 2]!) (word.setWidth 16) = word

def ImageMapped (mapping : LinuxMapping) (base : Address) (image : List (BitVec 8)) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

theorem address_offset (base : Address) (offset delta : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 delta =
      base + BitVec.ofNat 64 (offset + delta) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem offset_in_region {region : Region} (valid : region.Valid) {i : Nat} (inside : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  have bound : i < 2 ^ 64 := by omega
  have fit : region.base.toNat + i < 2 ^ 64 := by omega
  change region.base.toNat ≤ (region.base + BitVec.ofNat 64 i).toNat ∧
    (region.base + BitVec.ofNat 64 i).toNat < region.base.toNat + region.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt fit]
  omega

theorem region_span {region : Region} (valid : region.Valid) {offset width : Nat}
    (inside : offset + width ≤ region.size) : Span region (region.base + BitVec.ofNat 64 offset) width := by
  intro i hi
  rw [address_offset]
  exact offset_in_region valid (by omega)

theorem region_offset_exists {region : Region} {address : Address} (fit : region.Valid)
    (within : region.Contains address) : ∃ index < region.size, address = region.base + BitVec.ofNat 64 index := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at fit
  change region.base.toNat ≤ address.toNat ∧ address.toNat < region.base.toNat + region.size at within
  let index := address.toNat - region.base.toNat
  have indexFits : index < region.size := by dsimp [index]; omega
  refine ⟨index, indexFits, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show index < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + index < 2 ^ 64 by omega)]
  dsimp [index]
  omega

theorem mapped_half {mapping : LinuxMapping} {base : Address} {image : List (BitVec 8)}
    (loaded : ImageMapped mapping base image) {offset : Nat} (fits : offset + 2 ≤ image.length) :
    mappedBytes mapping (base + BitVec.ofNat 64 offset) 2 =
      BitVec.append image[offset + 1]! image[offset]! := by
  rw [mappedBytes_two, show 1#64 = BitVec.ofNat 64 1 by rfl, address_offset,
    loaded _ (by omega), loaded _ (by omega)]
  rfl

set_option maxHeartbeats 1500000 in
/-- Prove a live Sail fetch at a reviewed site. A compressed instruction may
  share a granule with bytes beyond the symbol. Those bytes are granted by the
  executable extent and have no effect on the decoder result. -/
theorem fetch_site_aligned {mapping : LinuxMapping} {s : Machine} {base : Address}
    {image : List (BitVec 8)} {extent : Nat} (valid : (Region.mk base extent).Valid)
    (alignedBase : base.toNat % 4 = 0) (loaded : ImageMapped mapping base image)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (ram : ∀ a width, (width = 2 ∨ width = 4) → a.toNat % width = 0 → Span ⟨base, extent⟩ a width →
      OrdinaryRead mapping s a width (.InstructionFetch ()))
    {site : Site} (geometry : ValidSite image extent site)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run s = .ok (Encoding.fetchResult site.encoding) s := by
  obtain ⟨lowerInImage, lowerInCode, even, large, lowerExact, classify⟩ := geometry
  let address := base + BitVec.ofNat 64 site.offset
  let low := lowBits site.encoding
  let high := mappedBytes mapping (address + 2#64) 2
  have offsetPC : address.toNat = base.toNat + site.offset := by
    have bound : base.toNat + extent ≤ 2 ^ 64 := valid
    change (base + BitVec.ofNat 64 site.offset).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show site.offset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2 ^ 64 by omega)]
  have aligned : Sail.BitVec.access address 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    rw [offsetPC]
    omega
  have lowWord : mappedBytes mapping address 2 = low :=
    (mapped_half loaded lowerInImage).trans lowerExact
  have highPC : address + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) :=
    address_offset base site.offset 2
  have whole (h : is_aligned_vaddr (.Virtaddr address) 4 = true) :
      (fetch_bytes address address 4).run s = .ok (.FetchBytes_Success (high ++ low)) s := by
    rw [word_aligned_of_toNat, offsetPC] at h
    have atWord : site.offset % 4 = 0 := by have := of_decide_eq_true h; omega
    have read := fetch_bytes_from_RAM address (ram address 4 (.inr rfl) (by rw [offsetPC]; omega) (region_span valid (large (.inl atWord))))
    rwa [mappedBytes_four, lowWord] at read
  have narrow (_ : is_aligned_vaddr (.Virtaddr address) 4 = false) :
      (fetch_bytes address address 2).run s = .ok (.FetchBytes_Success low) s := by
    have read := fetch_bytes_from_RAM address (ram address 2 (.inl rfl) (by rw [offsetPC]; omega) (region_span valid lowerInCode))
    rwa [lowWord] at read
  have follow (_ : is_aligned_vaddr (.Virtaddr address) 4 = false) (long : isRVC low = false) :
      (fetch_bytes address (address + 2#64) 2).run s = .ok (.FetchBytes_Success high) s := by
    have width : site.encoding.width = 4 := by
      cases shape : site.encoding with
      | base => rfl
      | compressed half =>
        change isRVC (lowBits site.encoding) = false at long
        rw [shape] at long classify
        change isRVC half = false at long
        rw [classify] at long
        contradiction
    have span : Span ⟨base, extent⟩ (address + 2#64) 2 := by
      rw [highPC]
      apply region_span valid
      have := large (.inr width)
      omega
    exact fetch_bytes_from_RAM address (ram _ 2 (.inl rfl) (by
      rw [BitVec.toNat_add, offsetPC]
      change ((base.toNat + site.offset + 2) % 2^64) % 2 = 0
      omega) span)
  rw [fetch_from_granules s address low high atPC aligned compressed whole narrow follow]
  cases shape : site.encoding with
  | compressed half =>
    simp only [shape] at classify
    have h : low = half := by change lowBits site.encoding = _; rw [shape]; rfl
    simp [h, classify, Encoding.fetchResult]
  | base word =>
    simp only [shape] at classify
    obtain ⟨classification, upperInImage, wholeWord⟩ := classify
    have h : low = word.setWidth 16 := by change lowBits site.encoding = _; rw [shape]; rfl
    have highExact : high = BitVec.append image[site.offset + 3]! image[site.offset + 2]! := by
      change mappedBytes mapping (address + 2#64) 2 = _
      rw [highPC, mapped_half loaded (by omega : site.offset + 2 + 2 ≤ image.length)]
    simp only [h, highExact, classification, Bool.false_eq_true, if_false, Encoding.fetchResult]
    exact congrArg (fun bits => EStateM.Result.ok (FetchResult.F_Base bits) s) wholeWord

theorem fetch_site {mapping : LinuxMapping} {s : Machine} {base : Address}
    {image : List (BitVec 8)} {extent : Nat} (valid : (Region.mk base extent).Valid)
    (alignedBase : base.toNat % 4 = 0) (loaded : ImageMapped mapping base image)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (ram : ∀ a width, (width = 2 ∨ width = 4) → Span ⟨base, extent⟩ a width →
      OrdinaryRead mapping s a width (.InstructionFetch ()))
    {site : Site} (geometry : ValidSite image extent site)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run s = .ok (Encoding.fetchResult site.encoding) s :=
  fetch_site_aligned valid alignedBase loaded compressed
    (fun a w width _ => ram a w width) geometry atPC

theorem covered_granules {base : Address} {extent : Nat} {image : List (BitVec 8)} {site : Site}
    (valid : (Region.mk base extent).Valid) (aligned : base.toNat % 4 = 0)
    (geometry : ValidSite image extent site) {g : Address × Nat}
    (seen : g ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding) :
    Span ⟨base, extent⟩ g.1 g.2 := by
  obtain ⟨_, low, _, full, _, _⟩ := geometry
  let pc := base + BitVec.ofNat 64 site.offset
  have pcNat : pc.toNat = base.toNat + site.offset := by
    have fit : base.toNat + extent ≤ 2 ^ 64 := valid
    change (base + BitVec.ofNat 64 site.offset).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show site.offset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2 ^ 64 by omega)]
  change g ∈ granulesAt pc site.encoding at seen
  unfold granulesAt at seen
  by_cases atWord : is_aligned_vaddr (.Virtaddr pc) 4 = true
  · rw [if_pos atWord] at seen
    obtain rfl := List.mem_singleton.mp seen
    rw [word_aligned_of_toNat, pcNat] at atWord
    have modEq := of_decide_eq_true atWord
    exact region_span valid (full (.inl (by omega)))
  · rw [if_neg atWord] at seen
    cases form : site.encoding with
    | compressed half =>
      rw [form] at seen
      obtain rfl := List.mem_singleton.mp seen
      exact region_span valid low
    | base bits =>
      rw [form] at seen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact region_span valid low
      · change Span ⟨base, extent⟩ (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2) 2
        rw [address_offset]
        apply region_span valid
        have fits := full (.inr (by rw [form]; rfl))
        omega

end Discv5.RISCV64.LinkedFetch
