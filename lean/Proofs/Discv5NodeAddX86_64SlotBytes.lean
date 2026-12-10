import Proofs.Discv5NodeAddX86_64CopyFrame
import Models.Discv5NodeAddX86_64Contract

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd

set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option linter.unusedSimpArgs false

theorem copy_readBytes_getElem (m : Mem) (base : Address) (n i : Nat) (within : i < n)
    (index : i < (Discv5.Copy.X86_64.readBytes m base n).length :=
      by simpa only [Discv5.Copy.X86_64.readBytes_length] using within) :
    (Discv5.Copy.X86_64.readBytes m base n)[i] = m.read (base + BitVec.ofNat 64 i) := by
  induction n generalizing base i with
  | zero => omega
  | succ n step =>
    cases i with
    | zero => simp [Discv5.Copy.X86_64.readBytes]
    | succ i =>
      simp only [Discv5.Copy.X86_64.readBytes, List.getElem_cons_succ]
      rw [step (base + 1) i (by omega)]
      congr 1
      rw [BitVec.ofNat_add]
      bv_decide

theorem copy_bytes_equality {a b : Mem} {dest src : Address} {n : Nat}
    (same : Discv5.Copy.X86_64.readBytes a dest n = Discv5.Copy.X86_64.readBytes b src n)
    {i : Nat} (within : i < n) :
    a.read (dest + BitVec.ofNat 64 i) = b.read (src + BitVec.ofNat 64 i) := by
  have eq := congrArg (fun bytes : List (BitVec 8) => bytes[i]?) same
  change (Discv5.Copy.X86_64.readBytes a dest n)[i]? = (Discv5.Copy.X86_64.readBytes b src n)[i]? at eq
  rw [List.getElem?_eq_getElem (by rwa [Discv5.Copy.X86_64.readBytes_length]),
    List.getElem?_eq_getElem (by rwa [Discv5.Copy.X86_64.readBytes_length])] at eq
  simpa only [Option.some.injEq, copy_readBytes_getElem _ _ _ _ within] using eq

theorem copy_destination_byte {g : Discv5.Copy.X86_64.Grants} {input output : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.Copy.X86_64.Entry g input)
    (done : Discv5.Copy.X86_64.Completed input output trace)
    {i : Nat} (within : i < input.regs.rdx.toNat) :
    output.mem.read (input.regs.rdi + BitVec.ofNat 64 i) =
      input.mem.read (input.regs.rsi + BitVec.ofNat 64 i) := by
  have written := (X86_64.discv5_copy.equal.reference g _ _ _ entry done).1
  exact copy_bytes_equality written within

theorem slot_offset_outside {base : Address} (valid : (⟨base,448⟩ : Region).Valid)
    {i off len : Nat} (within : i < 448) (ends : off + len ≤ 448)
    (outside : i < off ∨ off + len ≤ i) :
    ¬(⟨base + BitVec.ofNat 64 off,len⟩ : Region).Contains (base + BitVec.ofNat 64 i) := by
  intro hit
  have bound : base.toNat + 448 ≤ 2^64 := valid
  have addr (n : Nat) (hn : n < 448) :
      (base + BitVec.ofNat 64 n).toNat = base.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  by_cases empty : len = 0
  · subst len
    change _ ≤ _ ∧ _ < _ + 0 at hit
    omega
  · change (base + BitVec.ofNat 64 off).toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
      (base + BitVec.ofNat 64 i).toNat < (base + BitVec.ofNat 64 off).toNat + len at hit
    rw [addr i within, addr off (by omega)] at hit
    omega

theorem slot_push_outside {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (readyFacts : ZeroReady initial ready) {i : Nat} (within : i < 448) :
    ¬(stackSlice initial 96 8).Contains (ready.regs.r12 + BitVec.ofNat 64 i) := by
  have slot := zero_slot_region entry readyFacts
  have table := slot.2 _ (Discv5.Bucket.X86_64.offset_in slot.1 within)
  intro hit
  have frame := (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ hit
  exact entry.portableSeparate (tableLoan initial) (by simp) (stack initial)
    (List.mem_append_left _ (by simp)) _ table frame

theorem slot_copy_overlay {g : Discv5.Copy.X86_64.Grants} {input output : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.Copy.X86_64.Entry g input) (done : Discv5.Copy.X86_64.Completed input output trace)
    (base src : Address) (off len : Nat) (before original : Mem)
    (dst : input.regs.rdi = base + BitVec.ofNat 64 off) (size : input.regs.rdx.toNat = len)
    (readSource : Discv5.Copy.X86_64.readBytes input.mem input.regs.rsi len =
      Discv5.Copy.X86_64.readBytes original src len)
    (valid : (⟨base,448⟩ : Region).Valid) (ends : off + len ≤ 448)
    (frame : ∀ i < 448, ¬(Discv5.Copy.X86_64.destination input).Contains (base + BitVec.ofNat 64 i) →
      output.mem.read (base + BitVec.ofNat 64 i) = before.read (base + BitVec.ofNat 64 i)) :
    ∀ i < 448, output.mem.read (base + BitVec.ofNat 64 i) =
      if off ≤ i ∧ i < off + len then original.read (src + BitVec.ofNat 64 (i - off))
      else before.read (base + BitVec.ofNat 64 i) := by
  intro i within
  split
  · rename_i hit
    have addr : base + BitVec.ofNat 64 i = input.regs.rdi + BitVec.ofNat 64 (i - off) := by
      rw [dst, BitVec.add_assoc, ← BitVec.ofNat_add, show off + (i - off) = i by omega]
    rw [addr, copy_destination_byte entry done (by rw [size]; omega)]
    exact copy_bytes_equality readSource (by omega)
  · rename_i miss
    apply frame i within
    unfold Discv5.Copy.X86_64.destination
    rw [dst, size]
    exact slot_offset_outside valid within ends (by omega)

theorem copy1_slot_overlay {g : Grants} {initial ready zero one : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready zero)
    {trace : List Discv5.Copy.X86_64.Observation}
    (done : Discv5.Copy.X86_64.Completed (copy1Call initial ready zero) one trace) :
    ∀ j < 448, one.mem.read (ready.regs.r12 + BitVec.ofNat 64 j) =
      if 0 ≤ j ∧ j < 0 + 32 then
        initial.mem.read ((enrBase initial) + BitVec.ofNat 64 (j - 0))
      else (timerReady initial ready zero).mem.read (ready.regs.r12 + BitVec.ofNat 64 j) := by
  have regs := copy1_registers facts
  refine slot_copy_overlay (copy1_entry entry zeroFacts facts) done
    ready.regs.r12 (enrBase initial) 0 32 (timerReady initial ready zero).mem initial.mem
    ?_ ?_ ?_ (zero_slot_region entry zeroFacts).1 (by decide) ?_
  · simpa using regs.1
  · rw [regs.2.2.1] <;> rfl
  · rw [regs.2.1]
    exact copy1_source_original entry facts
  · intro j hj outside
    exact copy1_destination_frame entry zeroFacts facts done outside (slot_push_outside entry zeroFacts hj)

theorem copy2_slot_overlay {g : Grants} {initial ready one two : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready one)
    {trace : List Discv5.Copy.X86_64.Observation}
    (done : Discv5.Copy.X86_64.Completed (copy2Call initial one) two trace) :
    ∀ j < 448, two.mem.read (ready.regs.r12 + BitVec.ofNat 64 j) =
      if 32 ≤ j ∧ j < 32 + 33 then
        initial.mem.read ((enrBase initial + 32#64) + BitVec.ofNat 64 (j - 32))
      else one.mem.read (ready.regs.r12 + BitVec.ofNat 64 j) := by
  have regs := copy2_registers facts
  refine slot_copy_overlay (copy2_entry entry zeroFacts facts) done
    ready.regs.r12 (enrBase initial + 32#64) 32 33 one.mem initial.mem
    ?_ ?_ ?_ (zero_slot_region entry zeroFacts).1 (by decide) ?_
  · exact regs.1
  · rw [regs.2.2.1] <;> rfl
  · rw [regs.2.1]
    exact copy2_source_original entry facts
  · intro j hj outside
    exact copy2_destination_frame entry zeroFacts facts done outside (slot_push_outside entry zeroFacts hj)

theorem copy3_slot_overlay {g : Grants} {initial ready two three : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready two)
    {trace : List Discv5.Copy.X86_64.Observation}
    (done : Discv5.Copy.X86_64.Completed (copy3Call initial two) three trace) :
    ∀ j < 448, three.mem.read (ready.regs.r12 + BitVec.ofNat 64 j) =
      if 72 ≤ j ∧ j < 72 + 32 then
        (copy3Call initial two).mem.read ((initial.regs.rsp - 88#64) + BitVec.ofNat 64 (j - 72))
      else two.mem.read (ready.regs.r12 + BitVec.ofNat 64 j) := by
  have regs := copy3_registers facts
  refine slot_copy_overlay (copy3_entry entry zeroFacts facts) done
    ready.regs.r12 (initial.regs.rsp - 88#64) 72 32 two.mem (copy3Call initial two).mem
    ?_ ?_ ?_ (zero_slot_region entry zeroFacts).1 (by decide) ?_
  · exact regs.1
  · rw [regs.2.2.1] <;> rfl
  · rw [regs.2.1]
  · intro j hj outside
    exact copy3_destination_frame entry zeroFacts facts done outside (slot_push_outside entry zeroFacts hj)

theorem copy4_slot_overlay {g : Grants} {initial ready three four : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready three) (record : three.regs.rbp = recordBase initial)
    {trace : List Discv5.Copy.X86_64.Observation}
    (done : Discv5.Copy.X86_64.Completed (copy4Call initial ready three) four trace) :
    ∀ j < 448, four.mem.read (ready.regs.r12 + BitVec.ofNat 64 j) =
      if 144 ≤ j ∧ j < 144 + (recordLength initial) then
        initial.mem.read ((payloadBase initial) + BitVec.ofNat 64 (j - 144))
      else (copy4Arg initial ready three).mem.read (ready.regs.r12 + BitVec.ofNat 64 j) := by
  have regs := copy4_registers entry zeroFacts facts record
  refine slot_copy_overlay (copy4_entry entry zeroFacts facts record) done
    ready.regs.r12 (payloadBase initial) 144 (recordLength initial) (copy4Arg initial ready three).mem initial.mem
    ?_ ?_ ?_ (zero_slot_region entry zeroFacts).1 (by have lengthBound := entry.recordBound; omega) ?_
  · exact regs.1
  · rw [regs.2.2.1] <;> rfl
  · rw [regs.2.1]
    exact copy4_source_original entry zeroFacts facts
  · intro j hj outside
    exact copy4_destination_frame entry zeroFacts facts record done outside (slot_push_outside entry zeroFacts hj)

theorem slot_write_overlay {base : Address} (valid : (⟨base,448⟩ : Region).Valid)
    (m : Mem) (value : Val) {off width : Nat} (ends : off + width ≤ 448) (word : width ≤ 8)
    {i : Nat} (within : i < 448) :
    (m.writeN (base + BitVec.ofNat 64 off) value width).read (base + BitVec.ofNat 64 i) =
      if off ≤ i ∧ i < off + width then (value >>> (8 * (i - off))).setWidth 8
      else m.read (base + BitVec.ofNat 64 i) := by
  split
  · rename_i hit
    have address : base + BitVec.ofNat 64 i =
        (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 (i - off) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off + (i - off) = i by omega]
    rw [address]
    exact Discv5.Bucket.X86_64.read_written_byte _ _ _ _ _ (by omega) word
  · rename_i miss
    apply Discv5.Bucket.X86_64.writeN_outside
    intro j hj eq
    have extent := forward_slice _ valid off width (by omega) ends
    have hit := Discv5.Bucket.X86_64.offset_in extent.1 hj
    exact slot_offset_outside valid within ends (by omega) (eq ▸ hit)

theorem zero_slot_bytes {g : Grants} {initial ready zero : Cpu}
    (entry : Entry g initial enr) (facts : ZeroReady initial ready)
    {trace : List Discv5.Zero.X86_64.Observation}
    (done : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) zero trace)
    {i : Nat} (within : i < 448) : zero.mem.read (ready.regs.r12 + BitVec.ofNat 64 i) = 0 := by
  have zeroed := (X86_64.discv5_zero.equal.reference (zeroAuthority g) _ _ _
    (zero_entry entry facts) done).2 (ready.regs.r12 + BitVec.ofNat 64 i)
  have regs := zero_call_registers facts
  have hit := Discv5.Bucket.X86_64.offset_in (zero_slot_region entry facts).1 within
  change ready.regs.r12.toNat ≤ _ ∧ _ < ready.regs.r12.toNat + 448 at hit
  rw [zeroed, Discv5.Zero.reference, regs.1, regs.2.1]
  exact if_pos hit

theorem slot_field_values {g : Grants} {initial ready three : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready)
    (facts : Copy2Ready initial ready three) (record : three.regs.rbp = recordBase initial) :
    (copy4Arg initial ready three).mem =
      (three.mem.writeN (ready.regs.r12 + 112#64) (BitVec.ofNat 64 enr.seq.toNat) 8).writeN
        (ready.regs.r12 + 136#64) (BitVec.ofNat 64 (recordLength initial)) 8 := by
  have sequenceWord : three.mem.readSize .q (enrBase initial + 72#64) = BitVec.ofNat 64 enr.seq.toNat := by
    rw [← entry.sequence]
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
    have pos := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 72+i < 128 by omega)
    have located : (enrInput initial).Contains (enrBase initial + 72#64 + BitVec.ofNat 64 i) := by
      simpa [enrInput, BitVec.ofNat_add, BitVec.add_assoc] using pos
    have away := enr_outside entry located
    exact facts.frame _ away.1 away.2.1 away.2.2
  have lengthWord := field1_header_word entry zeroFacts facts (off := 16) (by decide)
  have seqReg : (fieldLoad1 initial three).regs.rax = BitVec.ofNat 64 enr.seq.toNat := by
    simpa [fieldLoad1, relative, Ea.addr, Ea.offset, movePC, Cpu.setReg, Cpu.setRip, Regs.set,
      Regs.get, Value.writeView_q, facts.source] using sequenceWord
  have lenReg : (fieldLoad2 initial ready three).regs.rdx = BitVec.ofNat 64 (recordLength initial) := by
    simp [fieldLoad2, fieldStore1, fieldLoad1, wordStore, relative, Ea.addr, Ea.offset,
      movePC, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView_q, record] at lengthWord ⊢
    refine lengthWord.trans ?_
    unfold recordLength
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have seqValue : (fieldLoad1 initial three).getReg .q .rax = BitVec.ofNat 64 enr.seq.toNat := by
    simpa only [Cpu.getReg, Regs.get, Value.trunc_q] using seqReg
  have lenValue : (fieldLoad2 initial ready three).getReg .q .rdx = BitVec.ofNat 64 (recordLength initial) := by
    simpa only [Cpu.getReg, Regs.get, Value.trunc_q] using lenReg
  change ((three.mem.writeN (ready.regs.r12 + 112#64) ((fieldLoad1 initial three).getReg .q .rax) 8).writeN
    (ready.regs.r12 + 136#64) ((fieldLoad2 initial ready three).getReg .q .rdx) 8) = _
  rw [seqValue, lenValue]

theorem timer_ready_slot_byte {g : Grants} {initial ready zero : Cpu}
    (entry : Entry g initial enr) (facts : ZeroReady initial ready)
    {i : Nat} (within : i < 448) :
    (timerReady initial ready zero).mem.read (ready.regs.r12 + BitVec.ofNat 64 i) =
      (slotFreshWrite initial ready zero).mem.read (ready.regs.r12 + BitVec.ofNat 64 i) := by
  by_cases update : currentTimer initial ready zero = 0#64
  · simp only [timerReady, update, if_pos]
    change (((slotFreshWrite initial ready zero).mem.writeN (stateBase initial+168#64) _ 8).read _) = _
    apply Discv5.Bucket.X86_64.writeN_outside
    intro j hj eq
    have member : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
    have timer := Discv5.Bucket.X86_64.offset_in (entry.writeValid _ member) hj
    have slot := zero_slot_region entry facts
    have table := slot.2 _ (Discv5.Bucket.X86_64.offset_in slot.1 within)
    exact refresh_table_apart entry _ (eq ▸ timer) table
  · simp only [timerReady, update, if_false]
    rfl

theorem timer_slot_store_values {g : Grants} {initial ready zero : Cpu}
    (entry : Entry g initial enr) (facts : ZeroReady initial ready)
    {trace : List Discv5.Zero.X86_64.Observation}
    (done : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) zero trace)
    (base : zero.regs.r15 = scratchBase initial) :
    (slotFreshWrite initial ready zero).mem =
      ((((zero.mem.writeN (ready.regs.r12 + 104#64) zero.regs.r14 1).writeN
        (ready.regs.r12 + 105#64) zero.regs.r13 1).writeN
        (ready.regs.r12 + 120#64) (initial.mem.readSize .q (scratchBase initial + 24#64)) 8).writeN
        (ready.regs.r12 + 128#64) (initial.mem.readSize .q (scratchBase initial + 24#64)) 8) := by
  have word := slot_bucket_scratch_word entry facts done (off := 24) (by decide)
  have r15 : (slotBucketWrite initial ready zero).regs.r15 = scratchBase initial := base
  have time : (slotTimeLoad initial ready zero).regs.rax =
      initial.mem.readSize .q (scratchBase initial + 24#64) := by
    change (slotBucketWrite initial ready zero).mem.readSize .q
      ((slotBucketWrite initial ready zero).regs.r15 + 24#64) = _
    rw [r15]
    exact word
  have time1 : (slotTimeLoad initial ready zero).getReg .q .rax =
      initial.mem.readSize .q (scratchBase initial + 24#64) := by
    simpa only [Cpu.getReg, Regs.get, Value.trunc_q] using time
  have time2 : (slotTimeWrite initial ready zero).getReg .q .rax =
      initial.mem.readSize .q (scratchBase initial + 24#64) := time1
  change ((((zero.mem.writeN (ready.regs.r12 + 104#64) (zero.getReg .b .r14) 1).writeN
    (ready.regs.r12 + 105#64) (zero.getReg .b .r13) 1).writeN
    (ready.regs.r12 + 120#64) ((slotTimeLoad initial ready zero).getReg .q .rax) 8).writeN
    (ready.regs.r12 + 128#64) ((slotTimeWrite initial ready zero).getReg .q .rax) 8) = _
  rw [time1, time2]
  have trunc (v : Val) (m : Mem) (p : Address) : m.writeN p (Value.trunc .b v) 1 = m.writeN p v 1 := by
    change m.write p ((Value.trunc .b v).setWidth 8) = m.write p (v.setWidth 8)
    apply congrArg (m.write p)
    simp only [Value.trunc, Size.mask]
    bv_decide
  rw [show zero.getReg .b .r14 = Value.trunc .b zero.regs.r14 from rfl,
    show zero.getReg .b .r13 = Value.trunc .b zero.regs.r13 from rfl, trunc, trunc]

set_option maxHeartbeats 1000000 in
theorem installed_slot_byte {g : Grants} {initial ready zero one two three four : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready)
    (facts1 : Copy1Ready initial ready zero) (facts2 : Copy2Ready initial ready one)
    (facts3 : Copy2Ready initial ready two) (facts4 : Copy2Ready initial ready three)
    (record : three.regs.rbp = recordBase initial)
    (scratch : zero.regs.r15 = scratchBase initial)
    {zt : List Discv5.Zero.X86_64.Observation} {t1 t2 t3 t4 : List Discv5.Copy.X86_64.Observation}
    (z : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) zero zt)
    (c1 : Discv5.Copy.X86_64.Completed (copy1Call initial ready zero) one t1)
    (c2 : Discv5.Copy.X86_64.Completed (copy2Call initial one) two t2)
    (c3 : Discv5.Copy.X86_64.Completed (copy3Call initial two) three t3)
    (c4 : Discv5.Copy.X86_64.Completed (copy4Call initial ready three) four t4)
    {i : Nat} (within : i < 448) :
    four.mem.read (ready.regs.r12 + BitVec.ofNat 64 i) =
      installedByte initial enr
        (fun j => (copy3Call initial two).mem.read (initial.regs.rsp - 88#64 + BitVec.ofNat 64 j))
        (zero.regs.r14.setWidth 8) (zero.regs.r13.setWidth 8) i := by
  have valid := (zero_slot_region entry zeroFacts).1
  rw [copy4_slot_overlay entry zeroFacts facts4 record c4 i within,
    slot_field_values entry zeroFacts facts4 record,
    slot_write_overlay valid _ _ (off := 136) (width := 8) (by decide) (by decide) within,
    slot_write_overlay valid _ _ (off := 112) (width := 8) (by decide) (by decide) within,
    copy3_slot_overlay entry zeroFacts facts3 c3 i within,
    copy2_slot_overlay entry zeroFacts facts2 c2 i within,
    copy1_slot_overlay entry zeroFacts facts1 c1 i within,
    timer_ready_slot_byte entry zeroFacts within,
    timer_slot_store_values entry zeroFacts z scratch,
    slot_write_overlay valid _ _ (off := 128) (width := 8) (by decide) (by decide) within,
    slot_write_overlay valid _ _ (off := 120) (width := 8) (by decide) (by decide) within,
    slot_write_overlay valid _ _ (off := 105) (width := 1) (by decide) (by decide) within,
    slot_write_overlay valid _ _ (off := 104) (width := 1) (by decide) (by decide) within,
    zero_slot_bytes entry zeroFacts z within]
  simp only [installedByte, slotWordByte, now, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rename_i hit
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + (i - 32) = i by omega]
          · split
            · rfl
            · split
              · rfl
              · split
                · rfl
                · split
                  · rename_i hit
                    simp only [show i = 105 by omega, Nat.sub_self, Nat.mul_zero, BitVec.ushiftRight_zero]
                  · split
                    · rename_i hit
                      simp only [show i = 104 by omega, Nat.sub_self, Nat.mul_zero, BitVec.ushiftRight_zero]
                    · rfl

theorem read_word_byte (m : Mem) (p : Address) {i : Nat} (within : i < 8) :
    m.read (p + BitVec.ofNat 64 i) = slotWordByte (m.readSize .q p) i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold slotWordByte
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp only [show j < 8 from hj, true_and]
  exact (Discv5.Bucket.X86_64.readN_bit m p 8 i j within hj (by omega)).symm

theorem read_endpoint_byte (m : Mem) (p : Address) {i : Nat} (within : i < 32) :
    m.read (p + BitVec.ofNat 64 i) = endpointByte (readEndpoint m p) i := by
  have offset (off : Nat) (bound : off ≤ i) :
      p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 off + BitVec.ofNat 64 (i-off) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off + (i-off) = i by omega]
  unfold endpointByte
  split
  · exact read_word_byte m p (by omega)
  · split
    · rw [offset 8 (by omega)]
      exact read_word_byte m (p+8#64) (by omega)
    · split
      · rw [offset 16 (by omega)]
        exact read_word_byte m (p+16#64) (by omega)
      · rw [offset 24 (by omega)]
        exact read_word_byte m (p+24#64) (by omega)

end Discv5.NodeAdd.X86_64
