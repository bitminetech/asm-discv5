import Models.Discv5RLPUIntRISCV64Replay
import Proofs.RISCV64LinuxRAM
import Proofs.Discv5StoreBERISCV64RAM
import Proofs.Discv5RLPUIntRISCV64

set_option linter.unusedSimpArgs false

namespace Discv5.RLPUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (Placement codeView virtualMemory patchRAM)

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  ⟨fun r h => (bc.protectedRegisters r h).trans (ab.protectedRegisters r h),
    bc.tags.trans ab.tags, bc.effects.trans ab.effects, bc.counter.trans ab.counter, bc.choice.trans ab.choice⟩

theorem update_keeps (s : Machine) (r : Register) (v : RegisterType r)
    (allowed : WritableRegister r = true) : Kept s (put s r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro q untouched
  apply read_put_other
  intro h
  subst q
  simp [allowed] at untouched

theorem patch_keeps (s : Machine) (a : Address) (byte : BitVec 8) :
    Kept s (patchRAM s a byte) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem retire_site {s after : Machine} {site : Site} (member : site ∈ sites)
    (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (execute : (executeScalar site.scalar).run (put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put after .PC next) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, scalar_of_site member, execute,
    run_tick after next atNext, run_pure]

theorem site_member (index : Fin 25) : siteAt index ∈ sites :=
  List.getElem_mem index.isLt

theorem address_span {base : Address} {off n : Nat} (valid : (textRegion base).Valid)
    (inside : off + n ≤ 76) :
    Span (textRegion base) (base + BitVec.ofNat 64 off) n := by
  intro i hi
  have total := valid
  change base.toNat + 76 ≤ 2 ^ 64 at total
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, textRegion, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off + i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (off + i) < 2 ^ 64 by omega)]
  omega

theorem site_geometry {site : Site} (member : site ∈ sites) :
    site.offset % 2 = 0 ∧ site.offset + 2 ≤ Image.riscv64Bytes.length ∧ (site.offset + 4 ≤ 76 ∨ (site.offset % 4 = 2 ∧ site.encoding.width = 2)) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def imageByte (off : Nat) : BitVec 8 := Image.riscv64Bytes[off]!

private def fetchByte (mapping : LinuxMapping) (base : Address) (off : Nat) : BitVec 8 :=
  if off < Image.riscv64Bytes.length then imageByte off else mapping.byteAt (base + BitVec.ofNat 64 off)

private def fetchHalf (mapping : LinuxMapping) (base : Address) (off : Nat) : BitVec 16 :=
  fetchByte mapping base (off + 1) ++ fetchByte mapping base off

private def imageHalf (off : Nat) : BitVec 16 := imageByte (off + 1) ++ imageByte off

private theorem fetchHalf_image (mapping : LinuxMapping) (base : Address) (off : Nat)
    (within : off + 2 ≤ Image.riscv64Bytes.length) :
    fetchHalf mapping base off = imageHalf off := by
  simp only [fetchHalf, imageHalf, fetchByte, if_pos (show off + 1 < Image.riscv64Bytes.length by omega),
    if_pos (show off < Image.riscv64Bytes.length by omega)]

theorem site_fetch_word (mapping : LinuxMapping) (base : Address) {site : Site} (member : site ∈ sites) :
    (if isRVC (fetchHalf mapping base site.offset) then .F_RVC (fetchHalf mapping base site.offset)
      else .F_Base (fetchHalf mapping base (site.offset + 2) ++ fetchHalf mapping base site.offset)) =
      site.encoding.fetchResult := by
  rw [fetchHalf_image mapping base site.offset (site_geometry member).2.1]
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem actual_fetch {layout : Placement} {initial before : Machine} {base : Address}
    {site : Site} (entry : Entry layout initial base)
    (members : site ∈ sites) (env : Kept initial before)
    (ramFrame : RAMFrame layout.ordinary initial before) (loaded : CodeLoaded layout base before)
    (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before := by
  let mapping := codeView layout before
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, within2, within4⟩ := site_geometry members
  change site.offset + 2 ≤ 76 at within2
  have baseValid := entry.codeExtent
  change base.toNat + 76 ≤ 2 ^ 64 at baseValid
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2 ^ 64 by omega)]
  have pcAligned := entry.codeAligned
  have ipEven : Sail.BitVec.access ip 0 = 0#1 :=
    halfword_aligned_of_toNat ip (by rw [ipNat]; omega)
  have two : (fetch_bytes ip ip 2).run before =
      .ok (.FetchBytes_Success (fetchHalf mapping base site.offset)) before := by
    have ram := entry.platform.fetchRAM before env ramFrame ip 2 (.inl rfl)
      (address_span entry.codeExtent (show site.offset + 2 ≤ 76 from by omega))
    rw [← mapped_half loaded]
    exact fetch_bytes_from_RAM ip ram.ordinary
  have fetchHi (h : site.offset + 4 ≤ 76) :
      (fetch_bytes ip (ip + 2#64) 2).run before =
        .ok (.FetchBytes_Success (fetchHalf mapping base (site.offset + 2))) before := by
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [upper, ← mapped_half loaded]
    exact fetch_bytes_from_RAM ip (entry.platform.fetchRAM before env ramFrame _ 2 (.inl rfl)
      (address_span entry.codeExtent h)).ordinary
  have fetchWord (h : site.offset + 4 ≤ 76) :
      (fetch_bytes ip ip 4).run before =
        .ok (.FetchBytes_Success (fetchHalf mapping base (site.offset + 2) ++ fetchHalf mapping base site.offset)) before := by
    have ram := fetch_bytes_from_RAM ip (entry.platform.fetchRAM before env ramFrame ip 4 (.inr rfl)
      (address_span entry.codeExtent h)).ordinary
    rw [mappedBytes_four, mapped_half loaded] at ram
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rwa [upper, mapped_half loaded] at ram
  have special (short : site.offset % 4 = 2 ∧ site.encoding.width = 2) :
      is_aligned_vaddr (.Virtaddr ip) 4 = false ∧ isRVC (fetchHalf mapping base site.offset) = true := by
    constructor
    · rw [word_aligned_of_toNat, ipNat]
      apply decide_eq_false
      omega
    · rw [fetchHalf_image mapping base site.offset within2]
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at members
      rcases members with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (exfalso; exact (by decide : ¬(_ ∧ _)) short) | rfl
  have fetched := fetch_from_granules before ip (fetchHalf mapping base site.offset) (fetchHalf mapping base (site.offset + 2))
    pc ipEven (entry.platform.profile before env).1
    (fun aligned => by
      rcases within4 with fit | short
      · exact fetchWord fit
      · exact False.elim (by have := (special short).1; simp_all))
    (fun _ => two)
    (fun _ notCompressed => by
      rcases within4 with fit | short
      · exact fetchHi fit
      · exact False.elim (by have := (special short).2; simp_all))
  rwa [site_fetch_word mapping base members] at fetched


end Discv5.RLPUInt.RISCV64
