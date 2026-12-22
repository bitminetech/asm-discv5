import Models.Discv5LoadBERISCV64Replay
import Proofs.RISCV64LinuxRAMData
import Proofs.Discv5LoadBERISCV64
import Proofs.Discv5LoadBE

set_option linter.unusedSimpArgs false

namespace Discv5.LoadBE.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem EnvironmentSame.refl (s : Machine) : EnvironmentSame s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EnvironmentSame.trans {a b c : Machine} (ab : EnvironmentSame a b) (bc : EnvironmentSame b c) :
    EnvironmentSame a c :=
  ⟨fun r h => (bc.protectedRegisters r h).trans (ab.protectedRegisters r h),
    bc.memory.trans ab.memory, bc.tags.trans ab.tags, bc.effects.trans ab.effects,
    bc.counter.trans ab.counter, bc.choice.trans ab.choice⟩

private theorem update_preserves (m : Machine) (r : Register) (v : RegisterType r)
    (allowed : WritableRegister r = true) : EnvironmentSame m (put m r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  intro q untouched
  apply read_put_other
  intro eq
  subst q
  simp [allowed] at untouched

private theorem scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem retire_site {s after : Machine} {site : Site} (member : site ∈ sites)
    (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (execute : (executeScalar site.scalar).run (put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put after .PC next) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, scalar_of_site member, execute,
    run_tick after next atNext, run_pure]

private theorem run_clear (s : Machine) :
    (execute_ITYPE 0 (.Regidx 0) (.Regidx 5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 0#64) := rfl

private theorem run_shift (s : Machine) (a : Address) (known : s.regs.get? .x5 = some a) :
    (execute_SHIFTIOP 8 (.Regidx 5) (.Regidx 5) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x5 (a <<< 8)) := by
  have read : (rX_bits (.Regidx 5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

private theorem run_merge (s : Machine) (a b : Address) (known : s.regs.get? .x5 = some a)
    (byte : s.regs.get? .x6 = some b) :
    (execute_RTYPE (.Regidx 6) (.Regidx 5) (.Regidx 5) .OR).run s =
      .ok (.Retire_Success ()) (put s .x5 (a ||| b)) := by
  have read : (rX_bits (.Regidx 5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a known]
  have readByte : (rX_bits (.Regidx 6)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 b byte]
  simp only [execute_RTYPE, run_bind, read, readByte, run_pure]
  rfl

private theorem run_inc (s : Machine) (a : Address) (known : s.regs.get? .x10 = some a) :
    (execute_ITYPE 1 (.Regidx 10) (.Regidx 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (a + 1#64)) := by
  have read : (rX_bits (.Regidx 10)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

private theorem run_dec (s : Machine) (a : Address) (known : s.regs.get? .x11 = some a) :
    (execute_ITYPE 4095 (.Regidx 11) (.Regidx 11) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x11 (a - 1#64)) := by
  have read : (rX_bits (.Regidx 11)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rw [BitVec.sub_eq_add_neg]
  rfl

private theorem run_move (s : Machine) (a : Address) (known : s.regs.get? .x5 = some a) :
    (execute_RTYPE (.Regidx 5) (.Regidx 0) (.Regidx 10) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x10 a) := by
  have zero : (rX_bits (.Regidx 0)).run s = .ok 0#64 s := rfl
  have read : (rX_bits (.Regidx 5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a known]
  simp only [execute_RTYPE, run_bind, zero, read, run_pure, BitVec.zero_add]
  rfl

private theorem run_branch (s : Machine) (pc n : Address)
    (atPC : s.regs.get? .PC = some pc) (count : s.regs.get? .x11 = some n)
    (aligned : Sail.BitVec.access (pc + 18#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 18 (.Regidx 0) (.Regidx 11) .BEQ).run s =
      .ok (.Retire_Success ()) (if n = 0#64 then put s .nextPC (pc + 18#64) else s) := by
  have read : (rX_bits (.Regidx 11)).run s = .ok n s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 n count]
  have zero : (rX_bits (.Regidx 0)).run s = .ok 0#64 s := rfl
  have target : (sign_extend (m := 64) (18 : BitVec 13)) = 18#64 := rfl
  have branch := permit_jump s _ aligned compressed
  by_cases take : n = 0#64
  <;> simp only [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, read, zero,
      target, RETIRE_SUCCESS, beq_iff_eq, take, if_true, if_false, branch]

private theorem site_member (index : Fin 10) : siteAt index ∈ sites :=
  List.getElem_mem index.isLt

theorem address_span {base : Address} {off n : Nat} (valid : (textRegion base).Valid)
    (inside : off + n ≤ Image.riscv64Bytes.length) :
    Span (textRegion base) (base + BitVec.ofNat 64 off) n := by
  intro i hi
  have total := valid
  change base.toNat + Image.riscv64Bytes.length ≤ 2 ^ 64 at total
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, textRegion, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off + i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (off + i) < 2 ^ 64 by omega)]
  omega

theorem site_geometry {site : Site} (member : site ∈ sites) :
    site.offset % 2 = 0 ∧ site.offset + 2 ≤ Image.riscv64Bytes.length ∧
      (site.offset % 4 = 0 → site.offset + 4 ≤ Image.riscv64Bytes.length) ∧
      (isRVC (imageHalf site.offset) = false → site.offset + 4 ≤ Image.riscv64Bytes.length) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem site_fetch_word {site : Site} (member : site ∈ sites) :
    (if isRVC (imageHalf site.offset) then .F_RVC (imageHalf site.offset)
      else .F_Base (imageHalf (site.offset + 2) ++ imageHalf site.offset)) =
      site.encoding.fetchResult := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem mapped_half {mapping : LinuxMapping} {base : Address} {off : Nat}
    (loaded : LoadedImage mapping base) (inside : off + 2 ≤ Image.riscv64Bytes.length) :
    mappedBytes mapping (base + BitVec.ofNat 64 off) 2 = imageHalf off := by
  have first := loaded off (by omega)
  have second := loaded (off + 1) (by omega)
  rw [mappedBytes_two]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, second, first]
  rfl

private theorem actual_fetch {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {n : Nat} {site : Site} (entry : Entry mapping initial base n)
    (members : site ∈ sites) (env : EnvironmentSame initial before)
    (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before := by
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, within2, withinWord, withinBase⟩ := site_geometry members
  have baseValid := entry.codeExtent
  change base.toNat + Image.riscv64Bytes.length ≤ 2 ^ 64 at baseValid
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2 ^ 64 by omega)]
  have pcAligned := entry.codeAlignment
  have ipEven : Sail.BitVec.access ip 0 = 0#1 :=
    halfword_aligned_of_toNat ip (by rw [ipNat]; omega)
  have wordAlignment : is_aligned_vaddr (.Virtaddr ip) 4 = decide (site.offset % 4 = 0) := by
    rw [word_aligned_of_toNat, ipNat]
    have modulo : (base.toNat + site.offset) % 4 = site.offset % 4 := by omega
    rw [modulo]
  have two : (fetch_bytes ip ip 2).run before =
      .ok (.FetchBytes_Success (imageHalf site.offset)) before := by
    have ram := entry.platform.fetchRAM before env ip 2 (.inl rfl)
      (address_span entry.codeExtent within2) (by omega)
    rw [← mapped_half entry.image within2]
    exact fetch_bytes_from_RAM ip ram
  have fetchHi (h : site.offset + 4 ≤ Image.riscv64Bytes.length) :
      (fetch_bytes ip (ip + 2#64) 2).run before =
        .ok (.FetchBytes_Success (imageHalf (site.offset + 2))) before := by
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [upper, ← mapped_half entry.image h]
    exact fetch_bytes_from_RAM ip (entry.platform.fetchRAM before env _ 2 (.inl rfl)
      (address_span entry.codeExtent h) (by
        rw [← upper,BitVec.toNat_add]
        change (ip.toNat + 2) % 2^64 % 2 = 0
        omega))
  have fetchWord (natural : ip.toNat % 4 = 0) (h : site.offset + 4 ≤ Image.riscv64Bytes.length) :
      (fetch_bytes ip ip 4).run before =
        .ok (.FetchBytes_Success (imageHalf (site.offset + 2) ++ imageHalf site.offset)) before := by
    have ram := fetch_bytes_from_RAM ip (entry.platform.fetchRAM before env ip 4 (.inr rfl)
      (address_span entry.codeExtent h) natural)
    rw [mappedBytes_four, mapped_half entry.image within2] at ram
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rwa [upper, mapped_half entry.image h] at ram
  have fetched := fetch_from_granules before ip (imageHalf site.offset) (imageHalf (site.offset + 2))
    pc ipEven (entry.platform.profile before env).1
    (fun yes => fetchWord (by rw [word_aligned_of_toNat] at yes; exact of_decide_eq_true yes)
      (withinWord (by simpa [wordAlignment] using yes))) (fun _ => two)
    (fun _ yes => fetchHi (withinBase yes))
  rwa [site_fetch_word members] at fetched

private theorem run_byte {mapping : LinuxMapping} {initial s : Machine} {base address : Address}
    {n : Nat} (entry : Entry mapping initial base n) (env : EnvironmentSame initial s)
    (known : s.regs.get? .x10 = some address) (loan : (byteLoan (pointer initial) n).Contains address) :
    (execute_LOAD 0 (.Regidx 10) (.Regidx 6) true 1).run s =
      .ok (.Retire_Success ()) (put s .x6 ((mapping.byteAt address).zeroExtend 64)) := by
  have read : (rX_bits (.Regidx 10#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 address known]
  have source : (get_transformed_data_addr (.Regidx 10#5) 0#64 (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      run_map, BitVec.add_zero, entry.platform.addressUnmasked s env address loan]
  obtain ⟨status, mode, atStatus, mp, satp⟩ := entry.platform.dataProfile s env
  have user : s.regs.get? .cur_privilege = some .User :=
    (env.protectedRegisters .cur_privilege rfl).trans entry.platform.user
  have mappedRead := byte_vmem_from_RAM status mode atStatus mp user satp (entry.platform.inputRAM s env address loan)
  have vm : (vmem_read (.Regidx 10#5) 0#64 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
    simp only [EStateM.run] at source mappedRead
    simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, source, mappedRead]
  exact execute_load_byte s (mapping.byteAt address) vm

theorem Retires.trans {base : Address} {a b c : Machine} {xs ys : List Access}
    (left : Retires base a xs b) (right : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction left with
  | done => exact right
  | next site valid pc fetched decoded retired preserves rest ih =>
    exact .next site valid pc fetched decoded retired preserves (ih right)

theorem Retires.preserves {base : Address} {a b : Machine} {trace : List Access}
    (run : Retires base a trace b) : EnvironmentSame a b := by
  induction run with
  | done => exact .refl _
  | next _ _ _ _ _ _ pres _ ih => exact pres.trans ih

private def stepPC (base : Address) (site : Site) : Address :=
  base + BitVec.ofNat 64 site.offset

private def sequentialPC (base : Address) (site : Site) : Address :=
  base + BitVec.ofNat 64 (site.offset + site.encoding.width)

private def startStep (base : Address) (site : Site) (s : Machine) : Machine :=
  put s .nextPC (sequentialPC base site)

private theorem at_site {mapping : LinuxMapping} {initial s after : Machine} {base next : Address}
    {n : Nat} (entry : Entry mapping initial base n) (env : EnvironmentSame initial s)
    (index : Fin 10) (pc : s.regs.get? .PC = some (stepPC base (siteAt index)))
    (execution : (executeScalar (siteAt index).scalar).run (startStep base (siteAt index) s) =
      .ok (.Retire_Success ()) after)
    (target : after.regs.get? .nextPC = some next) (preserves : EnvironmentSame s after) :
    Retires base s [observe (stepPC base (siteAt index)) (siteAt index) (pointer s)] (put after .PC next) := by
  have member := site_member index
  have fetched := actual_fetch entry member env pc
  have decoded := decoded_with_extensions s (entry.platform.profile s env).1
    (entry.platform.profile s env).2 member
  have beforeExec : stepPC base (siteAt index) + BitVec.ofNat 64 (siteAt index).encoding.width =
      sequentialPC base (siteAt index) := by
    simp only [stepPC, sequentialPC, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine .next (siteAt index) member pc fetched decoded
    (retire_site member _ _ pc (beforeExec.symm ▸ execution) target)
    (preserves.trans (update_preserves after .PC next rfl)) (.done _)

private theorem write_site {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {n : Nat} (entry : Entry mapping initial base n) (env : EnvironmentSame initial s)
    (index : Fin 10) (r : Register) (v : RegisterType r)
    (pc : s.regs.get? .PC = some (stepPC base (siteAt index)))
    (exec : (executeScalar (siteAt index).scalar).run (startStep base (siteAt index) s) =
      .ok (.Retire_Success ()) (put (startStep base (siteAt index) s) r v))
    (permitted : WritableRegister r = true) (rNext : .nextPC ≠ r) :
    let t := put (put (startStep base (siteAt index) s) r v) .PC (sequentialPC base (siteAt index))
    Retires base s [observe (stepPC base (siteAt index)) (siteAt index) (pointer s)] t ∧
      EnvironmentSame initial t := by
  let current := startStep base (siteAt index) s
  have after : (put current r v).regs.get? .nextPC = some (sequentialPC base (siteAt index)) := by
    rw [read_put_other _ _ _ _ rNext]
    exact read_put s .nextPC _
  have preserves := (update_preserves s .nextPC _ rfl).trans (update_preserves current r v permitted)
  have run := at_site entry env index pc exec after preserves
  exact ⟨run, env.trans run.preserves⟩

private theorem target_even {mapping : LinuxMapping} {initial : Machine} {base : Address}
    {n : Nat} (entry : Entry mapping initial base n) {off : Nat}
    (within : off < Image.riscv64Bytes.length) (even : off % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have bound := entry.codeExtent
  have aligned := entry.codeAlignment
  change base.toNat + Image.riscv64Bytes.length ≤ 2 ^ 64 at bound
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + off < 2 ^ 64 by omega)]
  omega

private def writeState (base : Address) (index : Fin 10) (s : Machine)
    (r : Register) (v : RegisterType r) : Machine :=
  put (put (startStep base (siteAt index) s) r v) .PC (sequentialPC base (siteAt index))

private def branchState (base : Address) (s : Machine) (count : Address) : Machine :=
  let issued := startStep base (siteAt 1) s
  if count = 0#64 then put (put issued .nextPC (base + 20#64)) .PC (base + 20#64)
  else put issued .PC (base + 4#64)

private theorem branch_site {mapping : LinuxMapping} {initial s : Machine}
    {base count : Address} {n : Nat} (entry : Entry mapping initial base n)
    (env : EnvironmentSame initial s) (pc : s.regs.get? .PC = some (base + 2#64))
    (length : s.regs.get? .x11 = some count) :
    Retires base s [observe (base + 2#64) (siteAt 1) (pointer s)] (branchState base s count) := by
  let issued := startStep base (siteAt 1) s
  have envStep := update_preserves s .nextPC (base + 4#64) rfl
  have addr : base + 2#64 + 18#64 = base + 20#64 := by
    rw [BitVec.add_assoc]
    rfl
  have atPC : issued.regs.get? .PC = some (base + 2#64) := by
    exact (read_put_other s .nextPC .PC _ (by decide)).trans pc
  have atLength : issued.regs.get? .x11 = some count :=
    (read_put_other s .nextPC .x11 _ (by decide)).trans length
  have aligned : Sail.BitVec.access (base + 2#64 + 18#64) 0 = 0#1 := by
    rw [addr]
    exact target_even entry (off := 20) (by decide) (by decide)
  have exe := run_branch issued (base + 2#64) count atPC atLength aligned
    (entry.platform.profile issued (env.trans envStep)).1
  rw [addr] at exe
  by_cases zero : count = 0#64
  · rw [if_pos zero] at exe
    unfold branchState
    rw [if_pos zero]
    exact at_site entry env 1 pc exe (read_put issued .nextPC _)
      (envStep.trans (update_preserves issued .nextPC _ rfl))
  · rw [if_neg zero] at exe
    unfold branchState
    rw [if_neg zero]
    exact at_site entry env 1 pc exe (read_put s .nextPC _) envStep

private theorem reset_site {mapping : LinuxMapping} {initial : Machine} {base : Address} {n : Nat}
    (entry : Entry mapping initial base n) :
    Retires base initial [observe base (siteAt 0) (pointer initial)] (writeState base 0 initial .x5 0#64) := by
  have run := (write_site entry (.refl _) 0 .x5 0#64 (by simpa [stepPC, siteAt, sites] using entry.pc)
    (run_clear _) rfl (by decide)).1
  have basePC : stepPC base (siteAt 0) = base := by simp [stepPC, siteAt, sites]
  rwa [basePC] at run

private theorem site_fallthrough (base : Address) (index next : Fin 10)
    (atNext : (siteAt index).offset + (siteAt index).encoding.width = (siteAt next).offset) :
    sequentialPC base (siteAt index) = stepPC base (siteAt next) := by
  simp only [sequentialPC, stepPC, atNext]

private theorem write_next_pc (base : Address) (index next : Fin 10) (s : Machine)
    (r : Register) (v : RegisterType r)
    (atNext : (siteAt index).offset + (siteAt index).encoding.width = (siteAt next).offset) :
    (writeState base index s r v).regs.get? .PC = some (stepPC base (siteAt next)) := by
  simp only [writeState, read_put, site_fallthrough base index next atNext]

private theorem finish_sites {mapping : LinuxMapping} {initial s : Machine} {base : Address} {n : Nat}
    (entry : Entry mapping initial base n) (env : EnvironmentSame initial s)
    (pc : s.regs.get? .PC = some (base + 2#64)) (count : s.regs.get? .x11 = some 0#64)
    (acc : s.regs.get? .x5 = some (accumulator s)) :
    ∃ final, Retires base s (finishTrace base) final ∧ final.regs.get? .PC = some (link initial) ∧
      final.regs.get? .x10 = some (accumulator s) ∧ ScratchResult s final [] := by
  let branched := branchState base s 0#64
  have first := branch_site entry env pc count
  have envBranch := env.trans first.preserves
  have branchPC : branched.regs.get? .PC = some (base + 20#64) := by
    simp only [branched, branchState, if_true, eq_self, read_put]
  have reg5 : (startStep base (siteAt 8) branched).regs.get? .x5 = some (accumulator s) := by
    simp (config := {decide := true}) only [branched, branchState, if_true, eq_self, startStep, read_put_other, acc]
  let moved := writeState base 8 branched .x10 (accumulator s)
  have move := write_site entry envBranch 8 .x10 (accumulator s) branchPC (run_move _ _ reg5) rfl
    (by decide)
  let exiting := startStep base (siteAt 9) moved
  have exitingEnv : EnvironmentSame initial exiting :=
    move.2.trans (update_preserves moved .nextPC (sequentialPC base (siteAt 9)) rfl)
  have lr : exiting.regs.get? .x1 = some (link initial) :=
    (exitingEnv.protectedRegisters .x1 rfl).trans entry.linkValue
  have exec := run_link_return exiting (link initial) (sequentialPC base (siteAt 9)) lr
    (read_put moved .nextPC _) (halfword_aligned_of_toNat _ entry.linkAligned)
    (entry.platform.profile exiting exitingEnv).1 (entry.platform.profile exiting exitingEnv).2
  let retState := put exiting .nextPC (link initial)
  have retEnv : EnvironmentSame moved retState :=
    (update_preserves moved .nextPC (sequentialPC base (siteAt 9)) rfl).trans
      (update_preserves exiting .nextPC (link initial) rfl)
  have movToReturn : moved.regs.get? .PC = some (stepPC base (siteAt 9)) :=
    write_next_pc base 8 9 branched .x10 (accumulator s) rfl
  have ret := at_site entry move.2 9 movToReturn exec (read_put exiting .nextPC _) retEnv
  let final := put retState .PC (link initial)
  have x10 : final.regs.get? .x10 = some (accumulator s) := by
    simp (config := {decide := true}) only [final, retState, exiting, moved, writeState, startStep,
      read_put_other, read_put]
  have resultWritten : final.regs.get? .x10 = some (pointer final) := by
    simp [pointer, x10]
  refine ⟨final, first.trans (move.1.trans ret), read_put _ _ _, x10, ⟨?_, resultWritten, ?_, ?_⟩⟩
  · simp (config := {decide := true}) only [final, retState, exiting, moved, writeState, startStep,
      branched, branchState, if_true, eq_self, read_put_other, count]
  · rw [x10]
    simp (config := {decide := true}) only [final, retState, exiting, moved, writeState, startStep,
      branched, branchState, if_true, eq_self, read_put_other, acc]
  · simp (config := {decide := true}) only [final, retState, exiting, moved, writeState, startStep,
      branched, branchState, if_true, eq_self, read_put_other, lastByte]

private theorem round_sites {mapping : LinuxMapping} {initial s : Machine} {base : Address} {n : Nat}
    (entry : Entry mapping initial base n) (env : EnvironmentSame initial s)
    (pc : s.regs.get? .PC = some (base + 2#64))
    (ptr : s.regs.get? .x10 = some (pointer s))
    (count : s.regs.get? .x11 = some (readLength s))
    (openLoop : readLength s ≠ 0#64)
    (acc : s.regs.get? .x5 = some (accumulator s))
    (inLoan : (byteLoan (pointer initial) n).Contains (pointer s)) :
    ∃ after, Retires base s (roundTrace base (pointer s)) after ∧
      after.regs.get? .PC = some (base + 2#64) ∧
      after.regs.get? .x10 = some (pointer s + 1#64) ∧
      after.regs.get? .x11 = some (readLength s - 1#64) ∧
      after.regs.get? .x5 = some (appendByte (accumulator s) (UInt8.ofBitVec (mapping.byteAt (pointer s)))) ∧
      after.regs.get? .x6 = some ((mapping.byteAt (pointer s)).zeroExtend 64) := by
  let branched := branchState base s (readLength s)
  have branch := branch_site entry env pc count
  have branchEnv := env.trans branch.preserves
  have branchPC : branched.regs.get? .PC = some (base + 4#64) := by
    simp only [branched, branchState, if_neg openLoop, read_put]
  have branchPointer : pointer branched = pointer s := by
    simp (config := {decide := true}) only [pointer, branched, branchState, if_neg openLoop, startStep, read_put_other]
  let loadIssued := startStep base (siteAt 2) branched
  have loadEnv : EnvironmentSame initial loadIssued :=
    branchEnv.trans (update_preserves branched .nextPC (sequentialPC base (siteAt 2)) rfl)
  have loadPtr : loadIssued.regs.get? .x10 = some (pointer s) := by
    simp (config := {decide := true}) only [loadIssued, branched, branchState, if_neg openLoop,
      startStep, read_put_other, ptr]
  let byte := (mapping.byteAt (pointer s)).zeroExtend 64
  let loaded := writeState base 2 branched .x6 byte
  have load := write_site entry branchEnv 2 .x6 byte branchPC
    (run_byte entry loadEnv loadPtr inLoan) rfl (by decide)
  have shiftRead : (startStep base (siteAt 3) loaded).regs.get? .x5 = some (accumulator s) := by
    simp (config := {decide := true}) only [loaded, writeState, branched, branchState, if_neg openLoop,
      startStep, read_put_other, acc]
  let shifted := writeState base 3 loaded .x5 (accumulator s <<< 8)
  have shift := write_site entry load.2 3 .x5 (accumulator s <<< 8)
    (write_next_pc base 2 3 branched .x6 byte rfl) (run_shift _ _ shiftRead) rfl (by decide)
  have mergeValue : (startStep base (siteAt 4) shifted).regs.get? .x5 = some (accumulator s <<< 8) := by
    simp (config := {decide := true}) only [shifted, writeState, startStep, read_put_other, read_put]
  have mergeByte : (startStep base (siteAt 4) shifted).regs.get? .x6 = some byte := by
    simp (config := {decide := true}) only [shifted, loaded, writeState, startStep, read_put_other, read_put]
  let sum := appendByte (accumulator s) (UInt8.ofBitVec (mapping.byteAt (pointer s)))
  let merged := writeState base 4 shifted .x5 sum
  have merge := write_site entry shift.2 4 .x5 sum
    (write_next_pc base 3 4 loaded .x5 (accumulator s <<< 8) rfl)
    (run_merge _ _ _ mergeValue mergeByte) rfl (by decide)
  have incPtr : (startStep base (siteAt 5) merged).regs.get? .x10 = some (pointer s) := by
    simp (config := {decide := true}) only [merged, shifted, loaded, branched, branchState, if_neg openLoop,
      writeState, startStep, read_put_other, ptr]
  let incremented := writeState base 5 merged .x10 (pointer s + 1#64)
  have increment := write_site entry merge.2 5 .x10 (pointer s + 1#64)
    (write_next_pc base 4 5 shifted .x5 sum rfl) (run_inc _ _ incPtr) rfl (by decide)
  have decCount : (startStep base (siteAt 6) incremented).regs.get? .x11 = some (readLength s) := by
    simp (config := {decide := true}) only [incremented, merged, shifted, loaded, branched, branchState,
      if_neg openLoop, writeState, startStep, read_put_other, count]
  let decremented := writeState base 6 incremented .x11 (readLength s - 1#64)
  have decrease := write_site entry increment.2 6 .x11 (readLength s - 1#64)
    (write_next_pc base 5 6 merged .x10 (pointer s + 1#64) rfl) (run_dec _ _ decCount) rfl (by decide)
  let jumpIssued := startStep base (siteAt 7) decremented
  have jumpEnv : EnvironmentSame initial jumpIssued :=
    decrease.2.trans (update_preserves decremented .nextPC (sequentialPC base (siteAt 7)) rfl)
  have jumpPC : decremented.regs.get? .PC = some (base + 18#64) :=
    write_next_pc base 6 7 incremented .x11 (readLength s - 1#64) rfl
  have jumpPC' : jumpIssued.regs.get? .PC = some (base + 18#64) :=
    (read_put_other decremented .nextPC .PC _ (by decide)).trans jumpPC
  have backTarget : base + 18#64 - 16#64 = base + 2#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  have aligned : Sail.BitVec.access (base + 18#64 - 16#64) 0 = 0#1 := by
    rw [backTarget]
    exact target_even entry (off := 2) (by decide) (by decide)
  have backExec := run_jump_back_16 jumpIssued (base + 18#64) (sequentialPC base (siteAt 7))
    jumpPC' (read_put decremented .nextPC _) aligned (entry.platform.profile jumpIssued jumpEnv).1
  rw [backTarget] at backExec
  let jumped := put jumpIssued .nextPC (base + 2#64)
  have backEnv := (update_preserves decremented .nextPC (sequentialPC base (siteAt 7)) rfl).trans
    (update_preserves jumpIssued .nextPC (base + 2#64) rfl)
  have back := at_site entry decrease.2 7 jumpPC backExec (read_put jumpIssued .nextPC _) backEnv
  have loadRun := load.1
  rw [branchPointer] at loadRun
  have joined := branch.trans (loadRun.trans (shift.1.trans
    (merge.1.trans (increment.1.trans (decrease.1.trans back)))))
  let after := put jumped .PC (base + 2#64)
  refine ⟨after, joined, read_put _ _ _, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) only [after, jumped, jumpIssued, decremented, incremented,
      writeState, startStep, read_put_other, read_put]
  · simp (config := {decide := true}) only [after, jumped, jumpIssued, decremented, writeState,
      startStep, read_put_other, read_put]
  · simp (config := {decide := true}) only [after, jumped, jumpIssued, decremented, incremented,
      merged, writeState, startStep, read_put_other, read_put]
    rfl
  · simp (config := {decide := true}) only [after, jumped, jumpIssued, decremented, incremented,
      merged, shifted, loaded, writeState, startStep, read_put_other, read_put]
    rfl

private theorem positive_word {k : Nat} (small : k + 1 ≤ 8) :
    BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
  intro h
  have nat := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)] at nat
  change k + 1 = 0 at nat
  omega

private theorem decrement_word (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_sub_ofNat_of_le (w := 64) (k + 1) 1 (by decide) (by omega)]
  exact congrArg _ (by omega)

private theorem pointer_in_loan {mapping : LinuxMapping} {s : Machine} {base : Address} {n i : Nat}
    (entry : Entry mapping s base n) (hi : i < n) :
    (byteLoan (pointer s) n).Contains (pointer s + BitVec.ofNat 64 i) := by
  have bound := entry.inputExtent
  change (pointer s).toNat + n ≤ 2 ^ 64 at bound
  simp only [Region.Contains, byteLoan, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (pointer s).toNat + i < 2 ^ 64 by omega)]
  omega

private theorem loop_replay {mapping : LinuxMapping} {initial : Machine} {base : Address} {n : Nat}
    (entry : Entry mapping initial base n) (remaining i : Nat) (s : Machine)
    (size : i + remaining = n) (env : EnvironmentSame initial s)
    (pc : s.regs.get? .PC = some (base + 2#64))
    (ptr : s.regs.get? .x10 = some (pointer s)) (atPtr : pointer s = pointer initial + BitVec.ofNat 64 i)
    (count : s.regs.get? .x11 = some (BitVec.ofNat 64 remaining))
    (acc : s.regs.get? .x5 = some (accumulator s)) :
    ∃ final, Retires base s (loopTrace base (pointer s) remaining) final ∧
      final.regs.get? .PC = some (link initial) ∧
      final.regs.get? .x10 = some (accumulate (accumulator s) (inputBytes mapping (pointer s) remaining)) ∧
      ScratchResult s final (inputBytes mapping (pointer s) remaining) := by
  induction remaining generalizing i s with
  | zero => exact finish_sites entry env pc count acc
  | succ k ih =>
    have countValue : readLength s = BitVec.ofNat 64 (k + 1) := by simp [readLength, count]
    have nonempty := countValue ▸ positive_word (k := k) (by have := entry.size; omega)
    have loan : (byteLoan (pointer initial) n).Contains (pointer s) := by
      rw [atPtr]
      exact pointer_in_loan entry (by omega)
    obtain ⟨after, first, afterPC, addr, countAfter, value, octet⟩ :=
      round_sites entry env pc ptr (by rwa [countValue]) nonempty acc loan
    have nextPtr : pointer after = pointer s + 1#64 := by simp [pointer, addr]
    have nextAcc : accumulator after =
        appendByte (accumulator s) (UInt8.ofBitVec (mapping.byteAt (pointer s))) := by simp [pointer, accumulator, value]
    have nextIndex : pointer after = pointer initial + BitVec.ofNat 64 (i + 1) := by
      rw [nextPtr, atPtr, BitVec.ofNat_add, BitVec.add_assoc]
    have count' : after.regs.get? .x11 = some (BitVec.ofNat 64 k) := by
      rwa [countValue, decrement_word k] at countAfter
    obtain ⟨final, tail, returned, result, scratch⟩ := ih (i + 1) after (by omega)
      (env.trans first.preserves) afterPC (by rwa [nextPtr]) nextIndex count' (by rwa [nextAcc])
    have joined := first.trans tail
    rw [nextPtr] at joined
    rw [nextPtr, nextAcc] at result
    have last := scratch.octet
    rw [octet, nextPtr] at last
    exact ⟨final, joined, returned, result, ⟨scratch.count, scratch.resultWritten, scratch.accumulator, last⟩⟩

/-- Complete fetched replay, actual U-mode Sail retirement, reference result and return. -/
theorem replay_with_scratch {mapping : LinuxMapping} {initial : Machine} {base : Address} {n : Nat}
    (entry : Entry mapping initial base n) :
    ∃ final, Retires base initial (callTrace base (pointer initial) n) final ∧
      final.regs.get? .PC = some (link initial) ∧
      (pointer final).toNat = reference (inputBytes mapping (pointer initial) n) ∧
      EnvironmentSame initial final ∧ ScratchResult initial final (inputBytes mapping (pointer initial) n) := by
  let start := writeState base 0 initial .x5 0#64
  have initializeLoop := reset_site entry
  have ptrStart : start.regs.get? .x10 = some (pointer initial) := by
    simp (config := {decide := true}) only [start, writeState, startStep, read_put_other, entry.address]
  have ptr : pointer start = pointer initial := by simp [pointer, ptrStart]
  have count : start.regs.get? .x11 = some (BitVec.ofNat 64 n) := by
    simp (config := {decide := true}) only [start, writeState, startStep, read_put_other, entry.count]
  have accStart : start.regs.get? .x5 = some 0#64 := by
    simp (config := {decide := true}) only [start, writeState, startStep, read_put_other, read_put]
  have acc : accumulator start = 0#64 := by simp [accumulator, accStart]
  obtain ⟨final, loop, link, value, scratch⟩ := loop_replay entry n 0 start (by omega)
    initializeLoop.preserves (write_next_pc base 0 1 initial .x5 0#64 rfl) (by rwa [ptr]) (by simp [ptr]) count (by rwa [acc])
  have run := initializeLoop.trans loop
  rw [ptr] at run
  have oldByte : start.regs.get? .x6 = initial.regs.get? .x6 := by
    simp (config := {decide := true}) only [start, writeState, startStep, read_put_other]
  have last := scratch.octet
  rw [ptr, oldByte] at last
  refine ⟨final, run, link, ?_, run.preserves, ⟨scratch.count, scratch.resultWritten, scratch.accumulator, last⟩⟩
  rw [ptr, acc] at value
  have loaded : pointer final = accumulate 0 (inputBytes mapping (pointer initial) n) := by simp [pointer, accumulator, value]
  rw [loaded]
  apply accumulate_matches_reference
  have length (address : Address) (count : Nat) : (inputBytes mapping address count).length = count := by
    induction count generalizing address with
    | zero => rfl
    | succ count ih => simp [inputBytes, ih]
  rw [length]
  exact entry.size

theorem replay {mapping : LinuxMapping} {initial : Machine} {base : Address} {n : Nat}
    (entry : Entry mapping initial base n) :
    ∃ final, Retires base initial (callTrace base (pointer initial) n) final ∧
      final.regs.get? .PC = some (link initial) ∧
      (pointer final).toNat = reference (inputBytes mapping (pointer initial) n) ∧
      EnvironmentSame initial final := by
  obtain ⟨final, run, returned, result, preserved, _⟩ := replay_with_scratch entry
  exact ⟨final, run, returned, result, preserved⟩

end Discv5.LoadBE.RISCV64
