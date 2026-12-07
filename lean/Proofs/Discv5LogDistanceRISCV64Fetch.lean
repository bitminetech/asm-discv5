import Models.Discv5LogDistanceRISCV64Replay
import Proofs.RISCV64LinuxRAMData
import Proofs.Discv5LogDistanceRISCV64

set_option linter.unusedSimpArgs false

namespace Discv5.LogDistance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem EnvironmentSame.refl (s : Machine) : EnvironmentSame s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EnvironmentSame.trans {a b c : Machine} (ab : EnvironmentSame a b) (bc : EnvironmentSame b c) :
    EnvironmentSame a c :=
  ⟨fun r h => (bc.protectedRegisters r h).trans (ab.protectedRegisters r h),
    bc.memory.trans ab.memory, bc.tags.trans ab.tags, bc.effects.trans ab.effects,
    bc.counter.trans ab.counter, bc.choice.trans ab.choice⟩

theorem update_preserves (m : Machine) (r : Register) (v : RegisterType r)
    (allowed : WritableRegister r = true) : EnvironmentSame m (put m r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  intro q untouched
  apply read_put_other
  intro eq
  subst q
  simp [allowed] at untouched

theorem scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem retire_site {s after : Machine} {site : Site} (member : site ∈ sites)
    (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (execute : (executeScalar site.scalar).run (put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put after .PC next) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, scalar_of_site member, execute,
    run_tick after next atNext, run_pure]

theorem site_member (index : Fin 20) : siteAt index ∈ sites :=
  List.getElem_mem index.isLt

theorem address_span {base : Address} {off n : Nat} (valid : (textRegion base).Valid)
    (inside : off + n ≤ 64) :
    Span (textRegion base) (base + BitVec.ofNat 64 off) n := by
  intro i hi
  have total := valid
  change base.toNat + 64 ≤ 2 ^ 64 at total
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, textRegion, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off + i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (off + i) < 2 ^ 64 by omega)]
  omega

theorem site_geometry {site : Site} (member : site ∈ sites) :
    site.offset % 2 = 0 ∧ site.offset + 2 ≤ Image.riscv64Bytes.length ∧ site.offset + 4 ≤ 64 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (rw [fetchHalf_image mapping base _ (by decide +kernel)]; rfl)

theorem mapped_half {mapping : LinuxMapping} {base : Address} {off : Nat}
    (loaded : LoadedImage mapping base) :
    mappedBytes mapping (base + BitVec.ofNat 64 off) 2 = fetchHalf mapping base off := by
  have byte (i : Nat) : mapping.byteAt (base + BitVec.ofNat 64 i) = fetchByte mapping base i := by
    unfold fetchByte
    split
    · exact loaded i ‹_›
    · rfl
  rw [mappedBytes_two, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [byte (off + 1), byte off]
  rfl

theorem actual_fetch {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {site : Site} (entry : Entry mapping initial base)
    (members : site ∈ sites) (env : EnvironmentSame initial before)
    (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before := by
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, within2, within4⟩ := site_geometry members
  have baseValid := entry.codeExtent
  change base.toNat + 64 ≤ 2 ^ 64 at baseValid
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2 ^ 64 by omega)]
  have pcAligned := entry.codeAlignment
  have ipEven : Sail.BitVec.access ip 0 = 0#1 :=
    halfword_aligned_of_toNat ip (by rw [ipNat]; omega)
  have two : (fetch_bytes ip ip 2).run before =
      .ok (.FetchBytes_Success (fetchHalf mapping base site.offset)) before := by
    have ram := entry.platform.fetchRAM before env ip 2 (.inl rfl)
      (address_span entry.codeExtent (show site.offset + 2 ≤ 64 from by omega))
    rw [← mapped_half entry.image]
    exact fetch_bytes_from_RAM ip ram
  have fetchHi (h : site.offset + 4 ≤ 64) :
      (fetch_bytes ip (ip + 2#64) 2).run before =
        .ok (.FetchBytes_Success (fetchHalf mapping base (site.offset + 2))) before := by
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [upper, ← mapped_half entry.image]
    exact fetch_bytes_from_RAM ip (entry.platform.fetchRAM before env _ 2 (.inl rfl)
      (address_span entry.codeExtent h))
  have fetchWord (h : site.offset + 4 ≤ 64) :
      (fetch_bytes ip ip 4).run before =
        .ok (.FetchBytes_Success (fetchHalf mapping base (site.offset + 2) ++ fetchHalf mapping base site.offset)) before := by
    have ram := fetch_bytes_from_RAM ip (entry.platform.fetchRAM before env ip 4 (.inr rfl)
      (address_span entry.codeExtent h))
    rw [mappedBytes_four, mapped_half entry.image] at ram
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rwa [upper, mapped_half entry.image] at ram
  have fetched := fetch_from_granules before ip (fetchHalf mapping base site.offset) (fetchHalf mapping base (site.offset + 2))
    pc ipEven (entry.platform.profile before env).1
    (fun _ => fetchWord within4) (fun _ => two)
    (fun _ _ => fetchHi within4)
  rwa [site_fetch_word mapping base members] at fetched


end Discv5.LogDistance.RISCV64
