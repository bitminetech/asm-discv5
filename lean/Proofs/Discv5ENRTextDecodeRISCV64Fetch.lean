import Proofs.Discv5ENRTextDecodeRISCV64
import Proofs.RISCV64LinuxRAM
import Models.Discv5CopyRISCV64Replay

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory)

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def CodeLoaded (layout : Placement) (base : Address) (s : Machine) : Prop :=
  ∀ i < Image.strictRISCV64Bytes.length,
    virtualMemory layout s (base + BitVec.ofNat 64 i) = Image.strictRISCV64Bytes[i]!

def textRegion (base : Address) : Region := ⟨base, 440⟩

structure FetchBoundary (layout : Placement) (s : Machine) (base : Address) : Prop where
  codeAligned : base.toNat % 4 = 0
  codeExtent : (textRegion base).Valid
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  fetchRAM : ∀ a width, (width = 2 ∨ width = 4) → Span (textRegion base) a width →
    ReadAt (codeView layout s) s a (layout.physical a) width (.InstructionFetch ())

theorem address_span {base : Address} {off n : Nat} (valid : (textRegion base).Valid)
    (inside : off + n ≤ 440) :
    Span (textRegion base) (base + BitVec.ofNat 64 off) n := by
  intro i hi
  have total := valid
  change base.toNat + 440 ≤ 2 ^ 64 at total
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, textRegion, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off + i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (off + i) < 2 ^ 64 by omega)]
  omega

private def imageByte (off : Nat) : BitVec 8 := Image.strictRISCV64Bytes[off]!

private def imageHalf (off : Nat) : BitVec 16 := imageByte (off + 1) ++ imageByte off

set_option maxHeartbeats 4000000 in
theorem site_geometry {site : Site} (member : site ∈ sites) :
    site.offset % 2 = 0 ∧ site.offset + 2 ≤ Image.strictRISCV64Bytes.length ∧ (site.offset + 4 ≤ 440 ∨
      (site.offset % 4 = 2 ∧ isRVC (imageHalf site.offset) = true)) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def fetchByte (mapping : LinuxMapping) (base : Address) (off : Nat) : BitVec 8 :=
  if off < Image.strictRISCV64Bytes.length then imageByte off else mapping.byteAt (base + BitVec.ofNat 64 off)

private def fetchHalf (mapping : LinuxMapping) (base : Address) (off : Nat) : BitVec 16 :=
  fetchByte mapping base (off + 1) ++ fetchByte mapping base off

private theorem fetchHalf_image (mapping : LinuxMapping) (base : Address) (off : Nat)
    (within : off + 2 ≤ Image.strictRISCV64Bytes.length) :
    fetchHalf mapping base off = imageHalf off := by
  simp only [fetchHalf, imageHalf, fetchByte, if_pos (show off + 1 < Image.strictRISCV64Bytes.length by omega),
    if_pos (show off < Image.strictRISCV64Bytes.length by omega)]

set_option maxHeartbeats 4000000 in
theorem site_fetch_word (mapping : LinuxMapping) (base : Address) {site : Site} (member : site ∈ sites) :
    (if isRVC (fetchHalf mapping base site.offset) then .F_RVC (fetchHalf mapping base site.offset)
      else .F_Base (fetchHalf mapping base (site.offset + 2) ++ fetchHalf mapping base site.offset)) =
      site.encoding.fetchResult := by
  rw [fetchHalf_image mapping base site.offset (site_geometry member).2.1]
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (rw [fetchHalf_image mapping base _ (by decide +kernel)]; rfl)

theorem mapped_half {layout : Placement} {s : Machine} {base : Address} {off : Nat}
    (loaded : CodeLoaded layout base s) :
    mappedBytes (codeView layout s) (base + BitVec.ofNat 64 off) 2 = fetchHalf (codeView layout s) base off := by
  let mapping := codeView layout s
  have byte (i : Nat) : mapping.byteAt (base + BitVec.ofNat 64 i) = fetchByte mapping base i := by
    unfold fetchByte
    split
    · exact loaded i ‹_›
    · rfl
  rw [mappedBytes_two, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [byte (off + 1), byte off]
  rfl

set_option maxRecDepth 5000 in
theorem actual_fetch {layout : Placement} {before : Machine} {base : Address}
    {site : Site} (entry : FetchBoundary layout before base)
    (members : site ∈ sites)
    (loaded : CodeLoaded layout base before)
    (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before := by
  let mapping := codeView layout before
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, within2, within4⟩ := site_geometry members
  change site.offset + 2 ≤ 440 at within2
  have baseValid := entry.codeExtent
  change base.toNat + 440 ≤ 2 ^ 64 at baseValid
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2 ^ 64 by omega)]
  have pcAligned := entry.codeAligned
  have ipEven : Sail.BitVec.access ip 0 = 0#1 :=
    halfword_aligned_of_toNat ip (by rw [ipNat]; omega)
  have two : (fetch_bytes ip ip 2).run before =
      .ok (.FetchBytes_Success (fetchHalf mapping base site.offset)) before := by
    have ram := entry.fetchRAM ip 2 (.inl rfl)
      (address_span entry.codeExtent within2)
    rw [← mapped_half loaded]
    exact fetch_bytes_from_RAM ip ram.ordinary
  have fetchHi (h : site.offset + 4 ≤ 440) :
      (fetch_bytes ip (ip + 2#64) 2).run before =
        .ok (.FetchBytes_Success (fetchHalf mapping base (site.offset + 2))) before := by
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [upper, ← mapped_half loaded]
    exact fetch_bytes_from_RAM ip (entry.fetchRAM _ 2 (.inl rfl)
      (address_span entry.codeExtent h)).ordinary
  have fetchWord (h : site.offset + 4 ≤ 440) :
      (fetch_bytes ip ip 4).run before =
        .ok (.FetchBytes_Success (fetchHalf mapping base (site.offset + 2) ++ fetchHalf mapping base site.offset)) before := by
    have ram := fetch_bytes_from_RAM ip (entry.fetchRAM ip 4 (.inr rfl)
      (address_span entry.codeExtent h)).ordinary
    rw [mappedBytes_four, mapped_half loaded] at ram
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rwa [upper, mapped_half loaded] at ram
  have fetched := fetch_from_granules before ip (fetchHalf mapping base site.offset) (fetchHalf mapping base (site.offset + 2))
    pc ipEven entry.compressed
    (fun aligned => fetchWord (within4.elim id fun tail => False.elim (by
      rw [word_aligned_of_toNat,decide_eq_true_eq,ipNat] at aligned
      omega))) (fun _ => two)
    (fun _ full => fetchHi (within4.elim id fun tail => False.elim (by
      rw [fetchHalf_image mapping base _ within2, tail.2] at full
      contradiction)))
  rwa [site_fetch_word mapping base members] at fetched


end Discv5.ENRTextDecode.RISCV64
