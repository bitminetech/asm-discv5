import Models.Discv5StoreBERISCV64Replay
import Proofs.Discv5StoreBERISCV64
import Proofs.Discv5StoreBERISCV64RAM
import Proofs.Discv5StoreBE

namespace Discv5.StoreBE.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Encoding Site)

theorem Kept.refl (s : Machine) : Kept s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  ⟨fun r h => (bc.protectedRegisters r h).trans (ab.protectedRegisters r h),
    bc.tags.trans ab.tags, bc.effects.trans ab.effects, bc.counter.trans ab.counter,
    bc.choice.trans ab.choice⟩

theorem put_keeps (m : Machine) (r : Register) (v : RegisterType r)
    (allowed : WritableRegister r = true) : Kept m (put m r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro q unchanged
  apply read_put_other
  intro eq
  subst q
  simp [allowed] at unchanged

theorem write_keeps (m : Machine) (physical : Address) (byte : BitVec 8) :
    Kept m (patchRAM m physical byte) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

private theorem scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem retire_site {s after : Machine} {site : Site} (member : site ∈ sites)
    (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (execute : (executeScalar site.scalar).run (put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put after .PC next) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, scalar_of_site member, execute,
    run_tick after next atNext, run_pure]

theorem run_initial (s : Machine) (n : Address) (value : s.regs.get? .x12 = some n) :
    (execute_SHIFTIOP 3 (.Regidx 12) (.Regidx 5) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x5 (bitCount n.toNat)) := by
  have read : (rX_bits (.Regidx 12)).run s = .ok n s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 n value]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rw [← initial_count]
  rfl

theorem run_dec (s : Machine) (a : Address) (known : s.regs.get? .x5 = some a) :
    (execute_ITYPE 4088 (.Regidx 5) (.Regidx 5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 (a - 8#64)) := by
  have read : (rX_bits (.Regidx 5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem run_srl (s : Machine) (n value : Address)
    (count : s.regs.get? .x5 = some n) (input : s.regs.get? .x11 = some value) :
    (execute_RTYPE (.Regidx 5) (.Regidx 11) (.Regidx 6) .SRL).run s =
      .ok (.Retire_Success ()) (put s .x6 (value >>> (n.toNat % 64))) := by
  have readCount : (rX_bits (.Regidx 5)).run s = .ok n s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 n count]
  have readValue : (rX_bits (.Regidx 11)).run s = .ok value s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 value input]
  simp only [execute_RTYPE, run_bind, readCount, readValue, run_pure]
  rfl

theorem run_inc (s : Machine) (a : Address) (known : s.regs.get? .x10 = some a) :
    (execute_ITYPE 1 (.Regidx 10) (.Regidx 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (a + 1#64)) := by
  have read : (rX_bits (.Regidx 10)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

theorem run_branch (s : Machine) (pc n : Address)
    (atPC : s.regs.get? .PC = some pc) (counter : s.regs.get? .x5 = some n)
    (aligned : Sail.BitVec.access (pc + 18#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 18 (.Regidx 0) (.Regidx 5) .BEQ).run s =
      .ok (.Retire_Success ()) (if n = 0#64 then put s .nextPC (pc + 18#64) else s) := by
  have read : (rX_bits (.Regidx 5#5)).run s = .ok n s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 n counter]
  have zero : (rX_bits (.Regidx 0#5)).run s = .ok 0#64 s := rfl
  have target : (sign_extend (m := 64) (18#13)) = 18#64 := rfl
  by_cases take : n = 0#64
  <;> simp [execute_BTYPE, run_read s .PC pc atPC, read, zero,
      target, RETIRE_SUCCESS, take, permit_jump s _ aligned compressed]

private def imageHalf (offset : Nat) : BitVec 16 :=
  imageBytes[offset + 1]! ++ imageBytes[offset]!

private theorem code_region_offset {base : Address} (fit : base.toNat + 24 ≤ 2 ^ 64)
    {i : Nat} (bound : i < 24) :
    (Region.mk base 24).Contains (base + BitVec.ofNat 64 i) := by
  have small : i < 2 ^ 64 := by omega
  have sum : base.toNat + i < 2 ^ 64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
  change base.toNat ≤ base.toNat + i ∧ base.toNat + i < base.toNat + 24
  exact ⟨by omega, by omega⟩

theorem code_span {base : Address} (fit : base.toNat + 24 ≤ 2 ^ 64)
    {i size : Nat} (bound : i + size ≤ 24) :
    Span (Region.mk base 24) (base + BitVec.ofNat 64 i) size := by
  intro j within
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact code_region_offset fit (by omega)

theorem code_pc_mod {base : Address} (baseAlign : base.toNat % 4 = 0)
    (fit : base.toNat + 24 ≤ 2 ^ 64) {i : Nat} (inside : i < 24) :
    (base + BitVec.ofNat 64 i).toNat % 4 = i % 4 := by
  have index : i < 2 ^ 64 := by omega
  have sum : base.toNat + i < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt index, Nat.mod_eq_of_lt sum]
  omega

private theorem half_loaded {layout : Placement} {base : Address} {s : Machine}
    (code : CodeLoaded layout base s) {i : Nat} (inside : i + 2 ≤ 24) :
    mappedBytes (codeView layout s) (base + BitVec.ofNat 64 i) 2 = imageHalf i := by
  rw [mappedBytes_two]
  simp only [codeView]
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have lo : i < imageBytes.length := by change i < 24; omega
  have hi : i + 1 < imageBytes.length := by change i + 1 < 24; omega
  have b0 := code ⟨i, lo⟩
  have b1 := code ⟨i+1, hi⟩
  rw [b0, b1]
  simp [imageHalf, getElem!_pos, lo, hi]

private theorem word_loaded {layout : Placement} {base : Address} {s : Machine}
    (code : CodeLoaded layout base s) {i : Nat} (inside : i + 4 ≤ 24) :
    mappedBytes (codeView layout s) (base + BitVec.ofNat 64 i) 4 =
      imageHalf (i + 2) ++ imageHalf i := by
  rw [mappedBytes_four, BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add,
    half_loaded code (by omega : i + 2 + 2 ≤ 24), half_loaded code (by omega : i + 2 ≤ 24)]

private theorem site_fetch_geometry {site : Site} (member : site ∈ sites) :
    site.offset + 2 ≤ 24 ∧ site.offset % 2 = 0 ∧
      (site.offset % 4 = 0 ∨ isRVC (imageHalf site.offset) = false → site.offset + 4 ≤ 24) ∧
      (if isRVC (imageHalf site.offset) then .F_RVC (imageHalf site.offset)
        else .F_Base (imageHalf (site.offset + 2) ++ imageHalf site.offset)) =
          Discv5.LoadBE.RISCV64.Encoding.fetchResult site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, rfl⟩

theorem fetch_site {layout : Placement} {initial s : Machine} {base : Address} {output : Region}
    (env : LinuxBoundary layout initial ⟨base, 24⟩ output) (stable : Kept initial s)
    (metadata : RAMFrame layout.ordinary initial s)
    (loaded : CodeLoaded layout base s) (baseAlign : base.toNat % 4 = 0)
    (fit : base.toNat + 24 ≤ 2 ^ 64)
    {site : Site} (member : site ∈ sites)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (Discv5.LoadBE.RISCV64.Encoding.fetchResult site.encoding) s := by
  obtain ⟨halfFit, even, wideFit, exactFetch⟩ := site_fetch_geometry member
  let pc := base + BitVec.ofNat 64 site.offset
  have modulus : pc.toNat % 4 = site.offset % 4 :=
    code_pc_mod baseAlign fit (by omega)
  have aligned : Sail.BitVec.access pc 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    omega
  have compress := (env.profile s stable).1
  have word (isWord : is_aligned_vaddr (.Virtaddr pc) 4 = true) :
      (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (imageHalf (site.offset + 2) ++ imageHalf site.offset)) s := by
    have fits : site.offset + 4 ≤ 24 := by
      apply wideFit
      left
      rw [word_aligned_of_toNat, modulus] at isWord
      exact of_decide_eq_true isWord
    have h := fetch_bytes_from_RAM pc ((env.fetchRAM s stable metadata pc 4 (Or.inr rfl) (code_span fit fits)).ordinary)
    rwa [word_loaded loaded fits] at h
  have low (_ : is_aligned_vaddr (.Virtaddr pc) 4 = false) :
      (fetch_bytes pc pc 2).run s = .ok (.FetchBytes_Success (imageHalf site.offset)) s := by
    have h := fetch_bytes_from_RAM pc ((env.fetchRAM s stable metadata pc 2 (Or.inl rfl) (code_span fit halfFit)).ordinary)
    rwa [half_loaded loaded halfFit] at h
  have high (_ : is_aligned_vaddr (.Virtaddr pc) 4 = false) (isLong : isRVC (imageHalf site.offset) = false) :
      (fetch_bytes pc (pc + 2#64) 2).run s = .ok (.FetchBytes_Success (imageHalf (site.offset + 2))) s := by
    have narrow : site.offset + 2 + 2 ≤ 24 := wideFit (Or.inr isLong)
    have next : pc + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      unfold pc
      rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    have h := fetch_bytes_from_RAM pc ((env.fetchRAM s stable metadata _ 2 (Or.inl rfl) (code_span fit narrow)).ordinary)
    rw [half_loaded loaded narrow] at h
    rwa [next]
  rw [fetch_from_granules s pc _ _ atPC aligned compress word low high, exactFetch]

theorem patch_keeps_code {layout : Placement} {base a : Address} {s : Machine} {output : Region}
    (loaded : CodeLoaded layout base s) (fit : base.toNat + 24 ≤ 2 ^ 64)
    (disjoint : ∀ a b, (Region.mk base 24).Contains a → output.Contains b → layout.physical a ≠ layout.physical b)
    (inside : output.Contains a) (byte : BitVec 8) :
    CodeLoaded layout base (patchRAM s (layout.physical a) byte) := by
  intro i
  have read : (Region.mk base 24).Contains (base + BitVec.ofNat 64 i.val) :=
    code_region_offset fit i.isLt
  have diff := disjoint _ _ read inside
  have natDiff : (layout.physical (base + BitVec.ofNat 64 i.val)).toNat ≠ (layout.physical a).toNat :=
    fun same => diff (BitVec.eq_of_toNat_eq same)
  have expected := loaded i
  unfold virtualMemory patchRAM at *
  change ((s.mem.insert (layout.physical a).toNat byte)[(layout.physical
    (base + BitVec.ofNat 64 i.val)).toNat]?).getD 0#8 = _
  rw [Std.ExtHashMap.getElem?_insert]
  simpa [natDiff, Ne.symm natDiff] using expected


theorem Retires.append {base : Address} {s t u : Machine} {left right : List Access}
    (prefixRun : Retires base s left t) (tailRun : Retires base t right u) :
    Retires base s (left ++ right) u := by
  induction prefixRun with
  | done => exact tailRun
  | next site member pc fetch decode retire frame rest ih =>
    exact .next site member pc fetch decode retire frame (ih tailRun)

theorem fetched_transition {layout : Placement} {initial before after : Machine} {base : Address}
    {output : Region} (env : LinuxBoundary layout initial ⟨base, 24⟩ output)
    (stable : Kept initial before) (metadata : RAMFrame layout.ordinary initial before)
    (loaded : CodeLoaded layout base before)
    (alignment : base.toNat % 4 = 0) (fit : base.toNat + 24 ≤ 2 ^ 64)
    {site : Site} (member : site ∈ sites)
    (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
    (frame : Kept before after) :
    Retires base before [observe (base + BitVec.ofNat 64 site.offset) site (pointer before)] after := by
  obtain ⟨compressed, landingPads⟩ := env.profile before stable
  exact .next site member pc (fetch_site env stable metadata loaded alignment fit member pc)
    (decoded_with_extensions before compressed landingPads member) retired frame (.done _)

end Discv5.StoreBE.RISCV64
