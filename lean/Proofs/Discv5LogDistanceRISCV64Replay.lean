import Proofs.Discv5LogDistanceRISCV64Execute
import Proofs.Discv5LogDistanceRISCV64Arithmetic

set_option linter.unusedSimpArgs false

namespace Discv5.LogDistance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem Retires.trans {base : Address} {a b c : Machine} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next site inImage pc fetched decoded retired preserved tail ih =>
    exact .next site inImage pc fetched decoded retired preserved (ih second)

theorem Retires.frame {base : Address} {a b : Machine} {xs : List Access}
    (run : Retires base a xs b) : EnvironmentSame a b := by
  induction run with
  | done => exact .refl _
  | next _ _ _ _ _ _ frame _ ih => exact frame.trans ih

private def advance (s : Machine) (next : Address) (r : Register) (value : RegisterType r) : Machine :=
  put (put (put s .nextPC next) r value) .PC next

private theorem advance_frame (s : Machine) (next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) : EnvironmentSame s (advance s next r value) :=
  (update_preserves s .nextPC next rfl).trans
    ((update_preserves _ r value allowed).trans (update_preserves _ .PC next rfl))

private theorem advance_pc (s : Machine) (next : Address) (r : Register) (value : RegisterType r) :
    (advance s next r value).regs.get? .PC = some next := read_put _ _ _

private theorem advance_written (s : Machine) (next : Address) (r : Register) (value : RegisterType r)
    (notPC : r ≠ .PC) : (advance s next r value).regs.get? r = some value := by
  unfold advance
  rw [read_put_other _ _ _ _ notPC, read_put]

private theorem advance_other (s : Machine) (next : Address) (r q : Register) (value : RegisterType r)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) (other : q ≠ r) :
    (advance s next r value).regs.get? q = s.regs.get? q := by
  unfold advance
  rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ other, read_put_other _ _ _ _ notNext]

private def branched (s : Machine) (fall target : Address) (take : Bool) : Machine :=
  if take then put (put (put s .nextPC fall) .nextPC target) .PC target
  else put (put s .nextPC fall) .PC fall

private theorem branch_frame (s : Machine) (fall target : Address) (take : Bool) :
    EnvironmentSame s (branched s fall target take) := by
  cases take
  · exact (update_preserves s .nextPC fall rfl).trans (update_preserves _ .PC fall rfl)
  · exact (update_preserves s .nextPC fall rfl).trans
      ((update_preserves _ .nextPC target rfl).trans (update_preserves _ .PC target rfl))

private theorem branch_pc (s : Machine) (fall target : Address) (take : Bool) :
    (branched s fall target take).regs.get? .PC = some (if take then target else fall) := by
  cases take <;> exact read_put _ _ _

private theorem branch_other (s : Machine) (fall target : Address) (take : Bool) (q : Register)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (branched s fall target take).regs.get? q = s.regs.get? q := by
  cases take <;> simp [branched, read_put_other, notPC, notNext]

private theorem record {mapping : LinuxMapping} {initial before after : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial before)
    (index : Fin 20) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset))
    {access : Access} (obs : observe (base + BitVec.ofNat 64 (siteAt index).offset) (siteAt index)
        (loadAddress (siteAt index) before) = access)
    (retired : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run before =
      .ok true after) (keeps : EnvironmentSame before after) :
    Retires base before [access] after := by
  have member := site_member index
  obtain ⟨compressed, pads⟩ := entry.platform.profile before frame
  rw [← obs]
  exact .next _ member pc (actual_fetch entry member frame pc)
    (decoded_with_extensions before compressed pads member) retired keeps (.done _)

private theorem linear {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (index : Fin 20) (pc next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) (notNext : .nextPC ≠ r)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (data : Address) (known : observe pc (siteAt index) (loadAddress (siteAt index) s) =
      observe pc (siteAt index) data)
    (execute : (executeScalar (siteAt index).scalar).run (put s .nextPC next) =
      .ok (.Retire_Success ()) (put (put s .nextPC next) r value)) :
    Retires base s [event base index data] (advance s next r value) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (advance s next r value) :=
    retire_site (site_member index) pc next atPC (increment ▸ execute)
      ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))
  apply record entry frame index (sitePC ▸ atPC) _ one (advance_frame s next r value allowed)
  simpa only [event, ← sitePC] using known

private theorem branch_step {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (index : Fin 20) (pc fall target : Address) (take : Bool)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = fall)
    (obs : observe pc (siteAt index) (loadAddress (siteAt index) s) = observe pc (siteAt index) 0)
    (execute : (executeScalar (siteAt index).scalar).run (put s .nextPC fall) =
      .ok (.Retire_Success ()) (if take then put (put s .nextPC fall) .nextPC target else put s .nextPC fall)) :
    Retires base s [event base index] (branched s fall target take) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (branched s fall target take) := by
    cases take with
    | false => exact retire_site (site_member index) pc fall atPC (increment ▸ execute) (read_put _ _ _)
    | true => exact retire_site (site_member index) pc target atPC (increment ▸ execute) (read_put _ _ _)
  apply record entry frame index (sitePC ▸ atPC) _ one (branch_frame s fall target take)
  simpa only [event, ← sitePC] using obs

private theorem add_offset (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem insn_target {mapping : LinuxMapping} {initial : Machine} {base : Address}
    (entry : Entry mapping initial base) (off : Nat) (small : off < 64) (even : off % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  have bound := entry.codeExtent
  change base.toNat + 64 ≤ 2^64 at bound
  apply halfword_aligned_of_toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2^64)]
  have aligned := entry.codeAlignment
  omega


private theorem loan_address {a : Address} (valid : (byteLoan a).Valid) {i : Nat} (small : i < 32) :
    (byteLoan a).Contains (a + BitVec.ofNat 64 i) := by
  change a.toNat + 32 ≤ 2^64 at valid
  simp only [Region.Contains, byteLoan, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : a.toNat + i < 2^64)]
  omega

private theorem extended_zero (value : BitVec 8) :
    value.zeroExtend 64 = 0#64 ↔ value = 0#8 := by
  constructor
  · intro zero
    have asNat := congrArg BitVec.toNat zero
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] at asNat
    exact BitVec.eq_of_toNat_eq asNat
  · rintro rfl
    rfl

private theorem scan {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (pc : s.regs.get? .PC = some (base + 2#64)) (i : Nat) (small : i < 32)
    (ix : s.regs.get? .x5 = some (BitVec.ofNat 64 i))
    (left : s.regs.get? .x10 = some (pointer initial)) :
    ∃ t, Retires base s (scanTrace base (pointer initial) (rightPointer initial) i) t ∧
      t.regs.get? .PC = some (if differingByte mapping (pointer initial) (rightPointer initial) i = 0#8
        then base + 26#64 else base + 40#64) ∧
      t.regs.get? .x6 = some ((differingByte mapping (pointer initial) (rightPointer initial) i).zeroExtend 64) ∧
      t.regs.get? .x5 = some (BitVec.ofNat 64 i) ∧ t.regs.get? .x10 = some (pointer initial) := by
  let ixv := BitVec.ofNat 64 i
  let a := pointer initial + ixv
  let b := rightPointer initial + ixv
  let av := (mapping.byteAt a).zeroExtend 64
  let bv := (mapping.byteAt b).zeroExtend 64
  let word := differingByte mapping (pointer initial) (rightPointer initial) i
  let w := word.zeroExtend 64
  let s1 := advance s (base + 6#64) .x6 a
  have f1 : EnvironmentSame s s1 := advance_frame _ _ _ _ rfl
  have e1 : Retires base s [event base 1] s1 := by
    apply linear entry frame 1 (base + 2#64) (base + 6#64) .x6 a rfl (by decide) pc rfl
      (add_offset base 2 4) 0 rfl
    exact left_addr _ _ _ ((read_put_other _ _ _ _ (by decide)).trans left)
      ((read_put_other _ _ _ _ (by decide)).trans ix)
  let s2 := advance s1 (base + 10#64) .x6 av
  have f2 : EnvironmentSame s1 s2 := advance_frame _ _ _ _ rfl
  have e2 : Retires base s1 [event base 2 a] s2 := by
    have addr1 : s1.regs.get? .x6 = some a := advance_written _ _ _ _ (by decide)
    have lease : (byteLoan (pointer initial)).Contains a := loan_address entry.leftExtent small
    have env := (frame.trans f1).trans (update_preserves s1 .nextPC (base + 10#64) rfl)
    refine linear entry (frame.trans f1) 2 (base + 6#64) (base + 10#64) .x6 av rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 6 4) a ?_ ?_
    · change observe _ _ ((s1.regs.get? .x6).getD 0) = _
      rw [addr1]
      rfl
    · exact run_byte_x6 entry.platform env ((read_put_other _ _ _ _ (by decide)).trans addr1) lease
  let s3 := advance s2 (base + 14#64) .x7 b
  have f3 : EnvironmentSame s2 s3 := advance_frame _ _ _ _ rfl
  have e3 : Retires base s2 [event base 3] s3 := by
    have all := (frame.trans f1).trans f2
    have rhs := (all.protectedRegisters .x11 rfl).trans entry.right
    have idx2 : s2.regs.get? .x5 = some ixv :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ix)
    apply linear entry all 3 (base + 10#64) (base + 14#64) .x7 b rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 10 4) 0 rfl
    exact right_addr _ _ _ ((read_put_other _ _ _ _ (by decide)).trans rhs)
      ((read_put_other _ _ _ _ (by decide)).trans idx2)
  let s4 := advance s3 (base + 18#64) .x7 bv
  have f4 : EnvironmentSame s3 s4 := advance_frame _ _ _ _ rfl
  have e4 : Retires base s3 [event base 4 b] s4 := by
    have addr3 : s3.regs.get? .x7 = some b := advance_written _ _ _ _ (by decide)
    have lease : (byteLoan (rightPointer initial)).Contains b := loan_address entry.rightExtent small
    have all := ((frame.trans f1).trans f2).trans f3
    refine linear entry all 4 (base + 14#64) (base + 18#64) .x7 bv rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 14 4) b ?_ ?_
    · change observe _ _ ((s3.regs.get? .x7).getD 0) = _
      rw [addr3]
      rfl
    · exact run_byte_x7 entry.rightPlatform
        (all.trans (update_preserves s3 .nextPC (base + 18#64) rfl))
        ((read_put_other _ _ _ _ (by decide)).trans addr3) lease
  let s5 := advance s4 (base + 22#64) .x6 w
  have f5 : EnvironmentSame s4 s5 := advance_frame _ _ _ _ rfl
  have e5 : Retires base s4 [event base 5] s5 := by
    have l4 : s4.regs.get? .x6 = some av :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (advance_written _ _ _ _ (by decide)))
    have r4 : s4.regs.get? .x7 = some bv := advance_written _ _ _ _ (by decide)
    have sameWord : av ^^^ bv = w := by
      simp only [av, bv, w, word, differingByte, idByte, a, b, ixv, BitVec.zeroExtend_eq_setWidth,
        BitVec.setWidth_xor]
    apply linear entry ((((frame.trans f1).trans f2).trans f3).trans f4) 5
      (base + 18#64) (base + 22#64) .x6 w rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 18 4) 0 rfl
    rw [← sameWord]
    exact byte_xor _ _ _ ((read_put_other _ _ _ _ (by decide)).trans l4)
      ((read_put_other _ _ _ _ (by decide)).trans r4)
  let take := decide (word ≠ 0#8)
  let t := branched s5 (base + 26#64) (base + 40#64) take
  have e6 : Retires base s5 [event base 6] t := by
    let before := put s5 .nextPC (base + 26#64)
    have wordReg : s5.regs.get? .x6 = some w := advance_written _ _ _ _ (by decide)
    have prior := ((((frame.trans f1).trans f2).trans f3).trans f4).trans f5
    have c := (entry.platform.profile before
      (prior.trans (update_preserves s5 .nextPC (base + 26#64) rfl))).1
    have oldPC : before.regs.get? .PC = some (base + 22#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_pc _ _ _ _)
    have aligned : Sail.BitVec.access (base + 22#64 + sign_extend (m := 64) (18 : BitVec 13)) 0 = 0#1 := by
      rw [show sign_extend (m := 64) (18 : BitVec 13) = 18#64 from rfl, add_offset base 22 18]
      exact insn_target entry 40 (by decide) (by decide)
    have exec := branch_nonzero before (base + 22#64) w 18 oldPC
      ((read_put_other _ _ _ _ (by decide)).trans wordReg) aligned c
    apply branch_step entry prior 6 (base + 22#64) (base + 26#64) (base + 40#64) take
      (advance_pc _ _ _ _) rfl (add_offset base 22 4) rfl
    rw [show sign_extend (m := 64) (18 : BitVec 13) = 18#64 from rfl, add_offset base 22 18] at exec
    by_cases hit : word = 0#8 <;> simpa [take, w, hit, extended_zero] using exec
  refine ⟨t, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), ?_, ?_, ?_, ?_⟩
  · have observed := branch_pc s5 (base + 26#64) (base + 40#64) take
    by_cases hit : word = 0#8 <;> simpa [t, take, word, hit] using observed
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      (advance_written _ _ _ _ (by decide))
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
            ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
              ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ix)))))
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
            ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
              ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans left)))))


private theorem miss {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (pc : s.regs.get? .PC = some (base + 26#64)) (i : Nat) (small : i < 32)
    (ix : s.regs.get? .x5 = some (BitVec.ofNat 64 i)) :
    ∃ t, Retires base s (missTrace base) t ∧
      t.regs.get? .PC = some (if i + 1 < 32 then base + 2#64 else base + 36#64) ∧
      t.regs.get? .x5 = some (BitVec.ofNat 64 (i + 1)) ∧ t.regs.get? .x10 = s.regs.get? .x10 := by
  let ixv := BitVec.ofNat 64 i
  let next := BitVec.ofNat 64 (i + 1)
  let s1 := advance s (base + 28#64) .x5 next
  have f1 : EnvironmentSame s s1 := advance_frame _ _ _ _ rfl
  have e1 : Retires base s [event base 7] s1 := by
    apply linear entry frame 7 (base + 26#64) (base + 28#64) .x5 next rfl (by decide)
      pc rfl (add_offset base 26 2) 0 rfl
    have arithmetic : ixv + 1#64 = next := by
      change BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1)
      rw [BitVec.ofNat_add]
    rw [← arithmetic]
    exact increment_index _ ixv ((read_put_other s .nextPC .x5 (base + 28#64) (by decide)).trans ix)
  let s2 := advance s1 (base + 32#64) .x7 32#64
  have f2 : EnvironmentSame s1 s2 := advance_frame _ _ _ _ rfl
  have e2 : Retires base s1 [event base 8] s2 := by
    apply linear entry (frame.trans f1) 8 (base + 28#64) (base + 32#64) .x7 32#64 rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 28 4) 0 rfl
    exact set_limit _
  let take := decide (i + 1 < 32)
  let t := branched s2 (base + 36#64) (base + 2#64) take
  have takeNat : next.toNat = i + 1 := Nat.mod_eq_of_lt (by omega)
  have atIndex : s2.regs.get? .x5 = some next :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (advance_written _ _ _ _ (by decide))
  have e3 : Retires base s2 [event base 9] t := by
    let before := put s2 .nextPC (base + 36#64)
    have prior := (frame.trans f1).trans f2
    have c := (entry.platform.profile before
      (prior.trans (update_preserves s2 .nextPC (base + 36#64) rfl))).1
    have oldPC : before.regs.get? .PC = some (base + 32#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_pc _ _ _ _)
    have target : base + 32#64 + sign_extend (m := 64) (-30 : BitVec 13) = base + 2#64 := by
      rw [BitVec.add_assoc]
      rfl
    have aligned : Sail.BitVec.access (base + 32#64 + sign_extend (m := 64) (-30 : BitVec 13)) 0 = 0#1 := by
      rw [target]
      exact insn_target entry 2 (by decide) (by decide)
    have exec := branch_lt before (base + 32#64) next 32#64 (-30) oldPC
      ((read_put_other _ _ _ _ (by decide)).trans atIndex)
      ((read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))) aligned c
    apply branch_step entry prior 9 (base + 32#64) (base + 36#64) (base + 2#64) take
      (advance_pc _ _ _ _) rfl (add_offset base 32 4) rfl
    rw [target, takeNat] at exec
    simpa [take] using exec
  refine ⟨t, e1.trans (e2.trans e3), ?_, ?_, ?_⟩
  · simpa [take, t] using branch_pc s2 (base + 36#64) (base + 2#64) take
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans atIndex
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)))

private theorem return_at {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (index : Fin 20) (atIndex : index = 11 ∨ index = 19)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset)) :
    ∃ t, Retires base s [event base index] t ∧ t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = s.regs.get? .x10 := by
  let address := base + BitVec.ofNat 64 (siteAt index).offset
  let fall := address + BitVec.ofNat 64 (siteAt index).encoding.width
  let dest := link initial
  let before := put s .nextPC fall
  let t := branched s fall dest true
  have live := frame.trans (update_preserves s .nextPC fall rfl)
  have linkReg : before.regs.get? .x1 = some dest :=
    (live.protectedRegisters .x1 rfl).trans entry.linkValue
  obtain ⟨compressed, pads⟩ := entry.platform.profile before live
  have aligned := halfword_aligned_of_toNat dest entry.linkAligned
  have exec := run_link_return before dest fall linkReg (read_put _ _ _) aligned compressed pads
  have instruction : (siteAt index).scalar = .JALR (0, .Regidx 1, .Regidx 0) := by
    rcases atIndex with rfl | rfl <;> rfl
  have obs : observe address (siteAt index) (loadAddress (siteAt index) s) =
      observe address (siteAt index) 0 := by rcases atIndex with rfl | rfl <;> rfl
  have run : Retires base s [event base index] t := by
    apply branch_step entry frame index address fall dest true pc rfl rfl obs
    rw [instruction]
    exact exec
  exact ⟨t, run, branch_pc _ _ _ _, branch_other _ _ _ _ _ (by decide) (by decide)⟩

private theorem zero {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (pc : s.regs.get? .PC = some (base + 36#64)) :
    ∃ t, Retires base s (zeroTrace base) t ∧ t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some 0#64 := by
  let s1 := advance s (base + 38#64) .x10 0#64
  have e1 : Retires base s [event base 10] s1 := by
    apply linear entry frame 10 (base + 36#64) (base + 38#64) .x10 0#64 rfl (by decide)
      pc rfl (add_offset base 36 2) 0 rfl
    exact clear_result _
  obtain ⟨t, rest, ret, value⟩ := return_at entry (frame.trans e1.frame) 11 (.inl rfl) (advance_pc _ _ _ _)
  exact ⟨t, e1.trans rest, ret, value.trans (advance_written _ _ _ _ (by decide))⟩


private theorem shift_round {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (pc : s.regs.get? .PC = some (base + 48#64))
    (word : BitVec 8) (acc : Nat)
    (wordReg : s.regs.get? .x6 = some (word.zeroExtend 64))
    (accReg : s.regs.get? .x7 = some (BitVec.ofNat 64 acc)) :
    ∃ t, Retires base s (shiftTrace base) t ∧
      t.regs.get? .PC = some (if word >>> 1 = 0#8 then base + 58#64 else base + 48#64) ∧
      t.regs.get? .x6 = some ((word >>> 1).zeroExtend 64) ∧
      t.regs.get? .x7 = some (BitVec.ofNat 64 (acc + 1)) := by
  let value := BitVec.ofNat 64 (acc + 1)
  let half := (word >>> 1).zeroExtend 64
  let s1 := advance s (base + 50#64) .x7 value
  have f1 : EnvironmentSame s s1 := advance_frame _ _ _ _ rfl
  have e1 : Retires base s [event base 15] s1 := by
    apply linear entry frame 15 (base + 48#64) (base + 50#64) .x7 value rfl (by decide)
      pc rfl (add_offset base 48 2) 0 rfl
    rw [show value = BitVec.ofNat 64 acc + 1#64 from BitVec.ofNat_add acc 1]
    exact increment_result _ _ ((read_put_other s .nextPC .x7 (base + 50#64) (by decide)).trans accReg)
  let s2 := advance s1 (base + 54#64) .x6 half
  have f2 : EnvironmentSame s1 s2 := advance_frame _ _ _ _ rfl
  have e2 : Retires base s1 [event base 16] s2 := by
    apply linear entry (frame.trans f1) 16 (base + 50#64) (base + 54#64) .x6 half rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 50 4) 0 rfl
    rw [show half = word.zeroExtend 64 >>> 1 from (extend_shiftDown word).symm]
    exact shift_byte _ _ ((read_put_other s1 .nextPC .x6 (base + 54#64) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans wordReg))
  let take := decide (word >>> 1 ≠ 0#8)
  let t := branched s2 (base + 58#64) (base + 48#64) take
  have halfReg : s2.regs.get? .x6 = some half := advance_written _ _ _ _ (by decide)
  have e3 : Retires base s2 [event base 17] t := by
    let before := put s2 .nextPC (base + 58#64)
    have prior := (frame.trans f1).trans f2
    have c := (entry.platform.profile before
      (prior.trans (update_preserves s2 .nextPC (base + 58#64) rfl))).1
    have oldPC : before.regs.get? .PC = some (base + 54#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_pc _ _ _ _)
    have target : base + 54#64 + sign_extend (m := 64) (-6 : BitVec 13) = base + 48#64 := by
      rw [BitVec.add_assoc]
      rfl
    have aligned : Sail.BitVec.access (base + 54#64 + sign_extend (m := 64) (-6 : BitVec 13)) 0 = 0#1 := by
      rw [target]
      exact insn_target entry 48 (by decide) (by decide)
    have exec := branch_nonzero before (base + 54#64) half (-6) oldPC
      ((read_put_other _ _ _ _ (by decide)).trans halfReg) aligned c
    apply branch_step entry prior 17 (base + 54#64) (base + 58#64) (base + 48#64) take
      (advance_pc _ _ _ _) rfl (add_offset base 54 4) rfl
    rw [target] at exec
    by_cases isZero : word >>> 1 = 0#8
    · rw [if_pos ((extended_zero (word >>> 1)).mpr isZero)] at exec
      simpa [take, isZero] using exec
    · rw [if_neg (fun h => isZero ((extended_zero (word >>> 1)).mp h))] at exec
      simpa [take, isZero] using exec
  refine ⟨t, e1.trans (e2.trans e3), ?_, ?_, ?_⟩
  · have observed := branch_pc s2 (base + 58#64) (base + 48#64) take
    by_cases isZero : word >>> 1 = 0#8 <;> simpa [take, t, isZero] using observed
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans halfReg
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advance_written _ _ _ _ (by decide)))

private theorem shift_loop {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (word : BitVec 8) (acc n : Nat) (count : bitLength word = n)
    (pc : s.regs.get? .PC = some (if n = 0 then base + 58#64 else base + 48#64))
    (wordReg : s.regs.get? .x6 = some (word.zeroExtend 64))
    (accReg : s.regs.get? .x7 = some (BitVec.ofNat 64 acc)) :
    ∃ t, Retires base s (List.replicate n (shiftTrace base)).flatten t ∧
      t.regs.get? .PC = some (base + 58#64) ∧
      t.regs.get? .x7 = some (BitVec.ofNat 64 (acc + n)) := by
  induction n generalizing s word acc with
  | zero => exact ⟨s, .done s, pc, accReg⟩
  | succ n ih =>
    have start : s.regs.get? .PC = some (base + 48#64) := by simpa using pc
    obtain ⟨u, step, upc, uw, ua⟩ := shift_round entry frame start word acc wordReg accReg
    have remaining : bitLength (word >>> 1) = n := by rw [shiftDown_bitLength, count]; omega
    have newPC : u.regs.get? .PC = some (if n = 0 then base + 58#64 else base + 48#64) := by
      by_cases z : n = 0
      · have h := (bitLength_zero_iff (word >>> 1)).mp (remaining.trans z)
        simpa [z, h] using upc
      · have h : word >>> 1 ≠ 0#8 := fun eq => z (remaining.symm.trans ((bitLength_zero_iff _).mpr eq))
        simpa [z, h] using upc
    obtain ⟨t, tail, finish, answer⟩ := ih (frame.trans step.frame) (word >>> 1) (acc + 1) remaining newPC uw ua
    exact ⟨t, step.trans tail, finish, by simpa [Nat.add_assoc, Nat.add_comm 1 n] using answer⟩

private theorem hit {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (pc : s.regs.get? .PC = some (base + 40#64))
    (word : BitVec 8) (nonzero : word ≠ 0#8) (i n : Nat) (iN : i + n = 31)
    (wReg : s.regs.get? .x6 = some (word.zeroExtend 64))
    (idx : s.regs.get? .x5 = some (BitVec.ofNat 64 i)) :
    ∃ t, Retires base s (hitTrace base (bitLength word)) t ∧
      t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (BitVec.ofNat 64 (8 * n + bitLength word)) := by
  let s1 := advance s (base + 42#64) .x7 31#64
  have f1 : EnvironmentSame s s1 := advance_frame _ _ _ _ rfl
  have e1 : Retires base s [event base 12] s1 := by
    apply linear entry frame 12 (base + 40#64) (base + 42#64) .x7 31#64 rfl (by decide)
      pc rfl (add_offset base 40 2) 0 rfl
    exact set_width _
  let s2 := advance s1 (base + 46#64) .x7 (BitVec.ofNat 64 n)
  have f2 : EnvironmentSame s1 s2 := advance_frame _ _ _ _ rfl
  have e2 : Retires base s1 [event base 13] s2 := by
    let p := put s1 .nextPC (base + 46#64)
    have ix1 : p.regs.get? .x5 = some (BitVec.ofNat 64 i) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans idx)
    have r1 : p.regs.get? .x7 = some 31#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have arith : 31#64 - BitVec.ofNat 64 i = BitVec.ofNat 64 n := by
      change BitVec.ofNat 64 31 - BitVec.ofNat 64 i = _
      rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega), show 31 - i = n by omega]
    apply linear entry (frame.trans f1) 13 (base + 42#64) (base + 46#64) .x7 (BitVec.ofNat 64 n)
      rfl (by decide) (advance_pc _ _ _ _) rfl (add_offset base 42 4) 0 rfl
    simpa [arith] using sub_index p 31#64 (BitVec.ofNat 64 i) r1 ix1
  let s3 := advance s2 (base + 48#64) .x7 (BitVec.ofNat 64 (8 * n))
  have e3 : Retires base s2 [event base 14] s3 := by
    let p := put s2 .nextPC (base + 48#64)
    have r2 : p.regs.get? .x7 = some (BitVec.ofNat 64 n) :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have arith : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      change BitVec.ofNat 64 n * BitVec.ofNat 64 8 = _
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    apply linear entry ((frame.trans f1).trans f2) 14 (base + 46#64) (base + 48#64) .x7
      (BitVec.ofNat 64 (8 * n)) rfl (by decide) (advance_pc _ _ _ _) rfl (add_offset base 46 2) 0 rfl
    simpa [arith] using scale_width p _ r2
  have init := e1.trans (e2.trans e3)
  have word3 : s3.regs.get? .x6 = some (word.zeroExtend 64) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans wReg))
  have positive : bitLength word ≠ 0 := fun h => nonzero ((bitLength_zero_iff _).mp h)
  obtain ⟨s4, shifts, pc4, acc4⟩ := shift_loop entry (frame.trans init.frame) word (8 * n)
    (bitLength word) rfl (by simpa [positive] using advance_pc s2 (base + 48#64) .x7 (BitVec.ofNat 64 (8 * n)))
    word3 (advance_written _ _ _ _ (by decide))
  let val := BitVec.ofNat 64 (8 * n + bitLength word)
  let s5 := advance s4 (base + 60#64) .x10 val
  have e5 : Retires base s4 [event base 18] s5 := by
    apply linear entry ((frame.trans init.frame).trans shifts.frame) 18 (base + 58#64) (base + 60#64)
      .x10 val rfl (by decide) pc4 rfl (add_offset base 58 2) 0 rfl
    exact move_result _ _ ((read_put_other _ _ _ _ (by decide)).trans acc4)
  obtain ⟨t, ret, addr, value⟩ := return_at entry
    (((frame.trans init.frame).trans shifts.frame).trans e5.frame) 19 (.inr rfl) (advance_pc _ _ _ _)
  exact ⟨t, init.trans (shifts.trans (e5.trans ret)), addr,
    value.trans (advance_written _ _ _ _ (by decide))⟩


private theorem loop {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    (entry : Entry mapping initial base) (frame : EnvironmentSame initial s)
    (i n : Nat) (rounds : i + n = 32)
    (pc : s.regs.get? .PC = some (if n = 0 then base + 36#64 else base + 2#64))
    (ix : s.regs.get? .x5 = some (BitVec.ofNat 64 i))
    (left : s.regs.get? .x10 = some (pointer initial)) :
    ∃ t, Retires base s (loopTrace base (pointer initial) (rightPointer initial)
      (differingByte mapping (pointer initial) (rightPointer initial)) i n) t ∧
      t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (BitVec.ofNat 64 (byteDistance
        (differingByte mapping (pointer initial) (rightPointer initial)) i n)) := by
  induction n generalizing s i with
  | zero => exact zero entry frame pc
  | succ n ih =>
    have start : s.regs.get? .PC = some (base + 2#64) := by simpa using pc
    have bound : i < 32 := by omega
    obtain ⟨u, scanned, upc, ux, ui, ul⟩ := scan entry frame start i bound ix left
    let word := differingByte mapping (pointer initial) (rightPointer initial) i
    have f := frame.trans scanned.frame
    by_cases same : word = 0#8
    · change differingByte mapping (pointer initial) (rightPointer initial) i = 0#8 at same
      have missPC : u.regs.get? .PC = some (base + 26#64) := by simpa [word, same] using upc
      obtain ⟨v, missed, vpc, vi, vl⟩ := miss entry f missPC i bound ui
      have nextPC : v.regs.get? .PC = some (if n = 0 then base + 36#64 else base + 2#64) := by
        rw [vpc]
        by_cases hn : n = 0
        · rw [if_pos hn, if_neg (by omega : ¬ i + 1 < 32)]
        · rw [if_neg hn, if_pos (by omega : i + 1 < 32)]
      obtain ⟨t, tail, ret, value⟩ := ih (f.trans missed.frame) (i + 1) (by omega)
        nextPC vi (vl.trans ul)
      refine ⟨t, ?_, ret, ?_⟩
      · simpa only [loopTrace, same, if_true] using scanned.trans (missed.trans tail)
      · simpa only [byteDistance, same, if_true] using value
    · change differingByte mapping (pointer initial) (rightPointer initial) i ≠ 0#8 at same
      have hitPC : u.regs.get? .PC = some (base + 40#64) := by simpa [word, same] using upc
      obtain ⟨t, tail, ret, value⟩ := hit entry f hitPC word same i n (by omega) ux ui
      refine ⟨t, ?_, ret, ?_⟩
      · simpa only [loopTrace, same, if_false] using scanned.trans tail
      · simpa only [byteDistance, same, if_false] using value

theorem replay {mapping : LinuxMapping} {s : Machine} {base : Address} (entry : Entry mapping s base) :
    ∃ t, Retires base s (callTrace mapping s base) t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some (BitVec.ofNat 64
        (reference (readNodeId mapping (pointer s)) (readNodeId mapping (rightPointer s)))) := by
  let s1 := advance s (base + 2#64) .x5 0#64
  have init : Retires base s [event base 0] s1 := by
    apply linear entry (EnvironmentSame.refl _) 0 base (base + 2#64) .x5 0#64 rfl (by decide)
      entry.pc (BitVec.add_zero _).symm rfl 0 rfl
    exact clear_index _
  have left : s1.regs.get? .x10 = some (pointer s) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans entry.left
  obtain ⟨t, tail, ret, value⟩ := loop entry init.frame 0 32 rfl (advance_pc _ _ _ _)
    (advance_written _ _ _ _ (by decide)) left
  rw [byteDistance_reference] at value
  exact ⟨t, init.trans tail, ret, value⟩

end Discv5.LogDistance.RISCV64
