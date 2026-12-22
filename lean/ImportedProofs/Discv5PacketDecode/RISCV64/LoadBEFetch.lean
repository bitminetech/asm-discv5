import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBEPlan

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site Encoding imageHalf imageByte textRegion LoadedImage)
open Discv5.RISCV64.LinuxRAM (LinuxMapping mappedBytes mappedBytes_two mappedBytes_four
  fetch_bytes_from_RAM fetch_from_granules halfword_aligned_of_toNat word_aligned_of_toNat)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  readView WrapperFetchPermission)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

theorem load_be_site_member (i : Fin 10) : loadBESitePlan i ∈ Discv5.LoadBE.RISCV64.sites := List.getElem_mem i.isLt

private theorem load_be_fetch_word {site : Site} (member : site ∈ Discv5.LoadBE.RISCV64.sites) :
    (if isRVC (imageHalf site.offset) then .F_RVC (imageHalf site.offset)
      else .F_Base (imageHalf (site.offset + 2) ++ imageHalf site.offset)) = site.encoding.fetchResult := by
  simp only [Discv5.LoadBE.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem load_be_mapped_half {mapping : LinuxMapping} {base : Addr} {off : Nat}
    (loaded : LoadedImage mapping base)
    (inside : off + 2 ≤ Discv5.LoadBE.Image.riscv64Bytes.length) :
    mappedBytes mapping (base + BitVec.ofNat 64 off) 2 = imageHalf off := by
  have first := loaded off (by omega)
  have second := loaded (off + 1) (by omega)
  rw [mappedBytes_two, BitVec.add_assoc, ← BitVec.ofNat_add, second, first]
  rfl

theorem load_be_fetch {base : Addr} {s : CPU} {m : RegisterMachine} {layout : TranslatedMemory}
    {site : Site} (member : site ∈ Discv5.LoadBE.RISCV64.sites) (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (align : base.toNat % 4 = 0) (fit : (textRegion base).Valid)
    (loaded : LoadedImage (readView s.mem layout.observed layout.observed) base)
    (grant : ∀ offset width, offset + width ≤ Discv5.LoadBE.Image.riscv64Bytes.length →
      s.mem.canExec (base + BitVec.ofNat 64 offset) width = true)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s) :
    (fetch ()).run m = .ok site.encoding.fetchResult m := by
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, within2, withinWord, withinBase⟩ := Discv5.LoadBE.RISCV64.site_geometry member
  change base.toNat + Discv5.LoadBE.Image.riscv64Bytes.length ≤ 2 ^ 64 at fit
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2 ^ 64 by omega)]
  have aligned : ip.toNat % 2 = 0 := by rw [ipNat]; omega
  have ipEven : Sail.BitVec.access ip 0 = 0#1 :=
    halfword_aligned_of_toNat ip (by rw [ipNat]; omega)
  have wordAlignment : is_aligned_vaddr (.Virtaddr ip) 4 = decide (site.offset % 4 = 0) := by
    rw [word_aligned_of_toNat, ipNat]
    have modulo : (base.toNat + site.offset) % 4 = site.offset % 4 := by omega
    rw [modulo]
  have two : (fetch_bytes ip ip 2).run m =
      .ok (.FetchBytes_Success (imageHalf site.offset)) m := by
    have ram := (authority ip 2 (.inl rfl) aligned (grant _ 2 within2)).ordinary
    rw [← load_be_mapped_half loaded within2]
    exact fetch_bytes_from_RAM ip ram
  have fetchHi (h : site.offset + 4 ≤ Discv5.LoadBE.Image.riscv64Bytes.length) :
      (fetch_bytes ip (ip + 2#64) 2).run m =
        .ok (.FetchBytes_Success (imageHalf (site.offset + 2))) m := by
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [upper, ← load_be_mapped_half loaded h]
    exact fetch_bytes_from_RAM ip ((authority _ 2 (.inl rfl)
      (by rw [← upper]; exact Discv5.Reseed.RISCV64.nextHalfEven ip aligned) (grant _ 2 h)).ordinary)
  have fetchWord (word : site.offset % 4 = 0) (h : site.offset + 4 ≤ Discv5.LoadBE.Image.riscv64Bytes.length) :
      (fetch_bytes ip ip 4).run m =
        .ok (.FetchBytes_Success (imageHalf (site.offset + 2) ++ imageHalf site.offset)) m := by
    have ram := fetch_bytes_from_RAM ip (authority ip 4 (.inr rfl) (by rw [ipNat]; omega) (grant _ 4 h)).ordinary
    rw [mappedBytes_four, load_be_mapped_half loaded within2] at ram
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rwa [upper, load_be_mapped_half loaded h] at ram
  have fetched := fetch_from_granules m ip (imageHalf site.offset) (imageHalf (site.offset + 2))
    (view.regs.pc.trans (congrArg some pc)) ipEven (run_currentlyEnabled_zca m profile.misa)
    (fun yes => by
      have word : site.offset % 4 = 0 := by simpa [wordAlignment] using yes
      exact fetchWord word (withinWord word)) (fun _ => two)
    (fun _ yes => fetchHi (withinBase yes))
  rwa [load_be_fetch_word member] at fetched

end Discv5.PacketDecode.RISCV64
