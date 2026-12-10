import Proofs.Discv5NodeAddX86_64CopyThird

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def fieldLoad1 (initial s : Cpu) := movePC s .rax (s.mem.readSize .q ((relative .rbx 72).addr s (s.rip + 4#64))) (sitePC initial.rip ⟨101, by decide⟩)
def fieldStore1 (initial ready s : Cpu) := wordStore (fieldLoad1 initial s) (sitePC initial.rip ⟨102, by decide⟩) (ready.regs.r12 + 112#64) .rax
def fieldLoad2 (initial ready s : Cpu) := movePC (fieldStore1 initial ready s) .rdx ((fieldStore1 initial ready s).mem.readSize .q ((relative .rbp 16).addr (fieldStore1 initial ready s) ((fieldStore1 initial ready s).rip + 4#64))) (sitePC initial.rip ⟨103, by decide⟩)
def fieldStore2 (initial ready s : Cpu) := wordStore (fieldLoad2 initial ready s) (sitePC initial.rip ⟨104, by decide⟩) (ready.regs.r12 + 136#64) .rdx
def fieldLoad3 (initial ready s : Cpu) := movePC (fieldStore2 initial ready s) .rsi ((fieldStore2 initial ready s).mem.readSize .q ((relative .rbp 8).addr (fieldStore2 initial ready s) ((fieldStore2 initial ready s).rip + 4#64))) (sitePC initial.rip ⟨105, by decide⟩)

theorem install_fields {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) (cursor : Cursor initial ⟨100, by decide⟩ s)
    (slot : s.regs.r12 = ready.regs.r12) :
    ∃ events, Replay initial.rip (continuation initial) s events (fieldLoad3 initial ready s) ∧
      Cursor initial ⟨105, by decide⟩ (fieldLoad3 initial ready s) ∧ events.length = 5 := by
  obtain ⟨a, ac⟩ := cursor.loadAt (j := ⟨101, by decide⟩) entry .rax (relative .rbx 72) 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨101, by decide⟩ (fieldLoad1 initial s) at ac
  have addr1 : (relative .r12 112).addr (fieldLoad1 initial s) ((fieldLoad1 initial s).rip + 5#64) = ready.regs.r12 + 112#64 := by
    simp [relative, Ea.addr, Ea.offset, fieldLoad1, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q, slot]
  obtain ⟨b, bc⟩ := ac.wordStoreAt (j := ⟨102, by decide⟩) entry .rax (relative .r12 112) (ready.regs.r12 + 112#64) 5
    (by decide +kernel) rfl addr1 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=112) (by decide))
  change Cursor initial ⟨102, by decide⟩ (fieldStore1 initial ready s) at bc
  obtain ⟨c, cc⟩ := bc.loadAt (j := ⟨103, by decide⟩) entry .rdx (relative .rbp 16) 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨103, by decide⟩ (fieldLoad2 initial ready s) at cc
  have addr2 : (relative .r12 136).addr (fieldLoad2 initial ready s) ((fieldLoad2 initial ready s).rip + 8#64) = ready.regs.r12 + 136#64 := by
    simp [relative, Ea.addr, Ea.offset, fieldLoad2, fieldStore1, fieldLoad1, wordStore, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q, slot]
  obtain ⟨d, dc⟩ := cc.wordStoreAt (j := ⟨104, by decide⟩) entry .rdx (relative .r12 136) (ready.regs.r12 + 136#64) 8
    (by decide +kernel) rfl addr2 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=136) (by decide))
  change Cursor initial ⟨104, by decide⟩ (fieldStore2 initial ready s) at dc
  obtain ⟨e, ec⟩ := dc.loadAt (j := ⟨105, by decide⟩) entry .rsi (relative .rbp 8) 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨105, by decide⟩ (fieldLoad3 initial ready s) at ec
  exact ⟨_, ((((a.append b).append c).append d).append e), ec, by simp⟩

def addRegisters (s : Cpu) (dst src : GPR) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set dst (s.regs.get dst + s.regs.get src)
    flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags
    rip := pc}

theorem Cursor.addRegistersAt {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial enr) (start : Cursor initial i s) (dst src : GPR)
    (op : instructionAt i = ⟨.bin .add .q (.reg dst) (.reg src), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := addRegisters s dst src (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = addRegisters s dst src (sitePC initial.rip j) := by
    rw [op, step_add_reg_reg .q dst src start.live, start.pc, site_add _ i j _ next]
    simp [addRegisters, Cpu.getReg, Flags.addResult, Value.writeView_q]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

def copy4Offset (initial ready s : Cpu) := addRegisters (fieldLoad3 initial ready s) .rsi .rbp (sitePC initial.rip ⟨106, by decide⟩)
def copy4Arg (initial ready s : Cpu) := movePC (copy4Offset initial ready s) .rdi ((copy4Offset initial ready s).regs.r12 + 144#64) (sitePC initial.rip ⟨107, by decide⟩)
def copy4Call (initial ready s : Cpu) := ((copy4Arg initial ready s).push .q (sitePC initial.rip ⟨108, by decide⟩)).setRip (childPC initial.rip .copy)

theorem copy4_prepare {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨105, by decide⟩ (fieldLoad3 initial ready s)) :
    ∃ events, Replay initial.rip (continuation initial) (fieldLoad3 initial ready s) events (copy4Arg initial ready s) ∧
      Cursor initial ⟨107, by decide⟩ (copy4Arg initial ready s) ∧ events.length = 2 := by
  obtain ⟨a, ac⟩ := cursor.addRegistersAt (j := ⟨106, by decide⟩) entry .rsi .rbp (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨106, by decide⟩ (copy4Offset initial ready s) at ac
  obtain ⟨b, bc⟩ := ac.leaAt (j := ⟨107, by decide⟩) entry .rdi .r12 144 8 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨107, by decide⟩ (copy4Arg initial ready s) at bc
  exact ⟨_, a.append b, bc, by simp⟩

theorem copy4_target (base : Val) :
    sitePC base ⟨107, by decide⟩ + 5#64 + (-8975 : Val) = childPC base .copy := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_copy4_call {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨107, by decide⟩ (copy4Arg initial ready s)) :
    Replay initial.rip (continuation initial) (copy4Arg initial ready s)
      [observe (copy4Arg initial ready s) (instructionAt ⟨107, by decide⟩)] (copy4Call initial ready s) := by
  let i : Site := ⟨107, by decide⟩
  have member : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .copy).Contains (childPC initial.rip .copy) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show 0 < childExtent .copy by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .copy) = true := (entry.codeGrant _ member _ position).2
  have effect : step (instructionAt i) (copy4Arg initial ready s) = copy4Call initial ready s := by
    change step ⟨.call (.rel (-8975)), 5⟩ (copy4Arg initial ready s) = _
    have can : canonical ((copy4Arg initial ready s).rip + 5#64 + (-8975 : Val)) = true := by
      rw [cursor.pc, copy4_target]; exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ cursor.live can, cursor.pc, copy4_target]
    have next : sitePC initial.rip ⟨107, by decide⟩ + 5#64 = sitePC initial.rip ⟨108, by decide⟩ := by
      apply site_add; decide +kernel
    rw [next]; rfl
  exact cursor.instruction entry effect rfl

theorem copy4_ready {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy3Call initial out) result trace)
    (live : result.ms = none) : Copy2Ready initial ready result := by
  have ce := copy3_entry entry zeroFacts facts
  have regs := copy3_registers facts
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ ce complete
  have r12 := congrArg (fun c : Cpu => c.regs.r12) abi.1
  have rbx := congrArg (fun c : Cpu => c.regs.rbx) abi.1
  have df := congrArg (fun c : Cpu => c.flags.df) abi.1
  have stack : result.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.2.1]; bv_decide
  have slot : result.regs.r12 = ready.regs.r12 := by
    simpa [Discv5.Copy.X86_64.kept, copy3Call, copy3Arg3, copy3Arg2, copy3Arg1,
      movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.slot] using r12
  have source : result.regs.rbx = enrBase initial := by
    simpa [Discv5.Copy.X86_64.kept, copy3Call, copy3Arg3, copy3Arg2, copy3Arg1,
      movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.source] using rbx
  have direction : result.flags.df = false := by
    change result.flags.df = (copy3Call initial out).flags.df at df
    exact df.trans regs.2.2.2.2.2.1
  refine ⟨live, direction, stack, slot, source, ?_⟩
  intro p outsideStack outsideTable outsideTimer
  have slotRegion := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slotRegion.1 72 32 (by omega) (by change 72+32 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy3Call initial out)).Contains p := by
    intro hit
    apply outsideTable
    apply slotRegion.2
    apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  exact copy3_mem_frame entry facts outsideStack outsideTable outsideTimer

theorem field_frame {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {p : Address} (outside : ¬(tableLoan initial).Contains p) :
    (copy4Arg initial ready s).mem.read p = s.mem.read p := by
  have region := zero_slot_region entry facts
  have away (off : Nat) (bound : off + 8 ≤ 448) :
      ∀ z < 8, p ≠ (ready.regs.r12 + BitVec.ofNat 64 off) + BitVec.ofNat 64 z := by
    intro z hz eq
    apply outside
    apply region.2
    have pos := Discv5.Bucket.X86_64.offset_in region.1 (show off + z < 448 by omega)
    rw [eq]
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using pos
  change (((fieldLoad2 initial ready s).mem.writeN (ready.regs.r12+136#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · change (((fieldLoad1 initial s).mem.writeN (ready.regs.r12+112#64) _ 8).read p) = _
    rw [Discv5.Bucket.X86_64.writeN_outside]
    · rfl
    · exact away 112 (by omega)
  · exact away 136 (by omega)

theorem header_position {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {off : Nat} (bound : off < 24) :
    (recordHeader initial).Contains (recordBase initial + BitVec.ofNat 64 off) := by
  have member : recordHeader initial ∈ readRegions initial := by simp [readRegions]
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) bound

theorem header_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {p : Address} (pos : (recordHeader initial).Contains p) :
    ¬(stack initial).Contains p ∧ ¬(tableLoan initial).Contains p ∧ ¬(refreshLoan initial).Contains p := by
  have member : recordHeader initial ∈ readRegions initial := by simp [readRegions]
  have ne : recordHeader initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 24 = 192 at h; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hit; exact entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit pos
  · intro hit; exact entry.portableSeparate (tableLoan initial) (by simp) (recordHeader initial)
      (List.mem_append_left _ (by simp)) _ hit pos
  · intro hit; exact entry.portableSeparate (refreshLoan initial) (by simp) (recordHeader initial)
      (List.mem_append_left _ (by simp)) _ hit pos

theorem header_word {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (facts : Copy2Ready initial ready s) {off : Nat} (bound : off + 8 ≤ 24) :
    s.mem.readSize .q (recordBase initial + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (recordBase initial + BitVec.ofNat 64 off) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have pos := header_position entry (show off+i < 24 by omega)
  have away := header_outside entry pos
  exact facts.frame _ away.1 away.2.1 away.2.2

theorem field1_header_word {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s)
    {off : Nat} (bound : off + 8 ≤ 24) :
    (fieldStore1 initial ready s).mem.readSize .q (recordBase initial + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (recordBase initial + BitVec.ofNat 64 off) := by
  rw [← header_word entry facts bound]
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  have pos := header_position entry (show off+i < 24 by omega)
  have away := (header_outside entry pos).2.1
  change ((s.mem.writeN (ready.regs.r12+112#64) _ 8).read _) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro j hj eq
  apply away
  have region := zero_slot_region entry zeroFacts
  have slot := Discv5.Bucket.X86_64.offset_in region.1 (show 112+j < 448 by omega)
  apply region.2
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  rw [eq]
  simpa [BitVec.ofNat_add, BitVec.add_assoc] using slot

theorem field2_header_word {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s)
    {off : Nat} (bound : off + 8 ≤ 24) :
    (fieldStore2 initial ready s).mem.readSize .q (recordBase initial + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (recordBase initial + BitVec.ofNat 64 off) := by
  rw [← header_word entry facts bound]
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  have pos := header_position entry (show off+i < 24 by omega)
  have away := (header_outside entry pos).2.1
  change (copy4Arg initial ready s).mem.read _ = _
  apply field_frame entry zeroFacts
  simpa [BitVec.ofNat_add, BitVec.add_assoc] using away

theorem copy4_registers {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s)
    (record : s.regs.rbp = recordBase initial) :
    (copy4Call initial ready s).regs.rdi = ready.regs.r12 + 144#64 ∧
    (copy4Call initial ready s).regs.rsi = payloadBase initial ∧
    (copy4Call initial ready s).regs.rdx = initial.mem.readSize .q (recordBase initial + 16#64) ∧
    (copy4Call initial ready s).regs.rsp = initial.regs.rsp - 96#64 ∧
    (copy4Call initial ready s).rip = childPC initial.rip .copy ∧
    (copy4Call initial ready s).flags.df = false ∧ (copy4Call initial ready s).ms = none := by
  have h16 := field1_header_word entry zeroFacts facts (off := 16) (by decide)
  have h8 := field2_header_word entry zeroFacts facts (off := 8) (by decide)
  simp [copy4Call, copy4Arg, copy4Offset, addRegisters, fieldLoad3, fieldStore2, fieldLoad2,
    fieldStore1, fieldLoad1, wordStore, relative, Ea.addr, Ea.offset, payloadBase, movePC,
    Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.slot,
    facts.stackPointer, facts.direction, facts.live, record, BitVec.sub_sub] at h16 h8 ⊢
  simp [BitVec.add_comm] at h8 h16
  simp only [h16] at h8
  simp [h8, h16, BitVec.add_comm, Flags.add, Flags.fromResult, facts.direction]

theorem copy4_return (initial ready s : Cpu) :
    Discv5.Copy.X86_64.continuation (copy4Call initial ready s) = sitePC initial.rip ⟨108, by decide⟩ := by
  unfold Discv5.Copy.X86_64.continuation copy4Call
  change (((copy4Arg initial ready s).mem.writeSize .q ((copy4Arg initial ready s).regs.rsp - 8#64)
    (sitePC initial.rip ⟨108, by decide⟩)).readSize .q ((copy4Arg initial ready s).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem copy4_mem_frame {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s) {p : Address} (outsideStack : ¬(stack initial).Contains p)
    (outsideTable : ¬(tableLoan initial).Contains p) (outsideTimer : ¬(refreshLoan initial).Contains p) :
    (copy4Call initial ready s).mem.read p = initial.mem.read p := by
  change (((copy4Arg initial ready s).mem.writeSize .q ((copy4Arg initial ready s).regs.rsp - 8#64) _).read p) = _
  have sp : (copy4Arg initial ready s).regs.rsp = initial.regs.rsp - 88#64 := by
    simp [copy4Arg, copy4Offset, addRegisters, fieldLoad3, fieldStore2, fieldLoad2, fieldStore1, fieldLoad1, wordStore, movePC, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q, facts.stackPointer]
  rw [sp, BitVec.sub_sub]
  change (((copy4Arg initial ready s).mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · rw [field_frame entry zeroFacts outsideTable]
    exact facts.frame p outsideStack outsideTable outsideTimer
  · intro i hi eq
    apply outsideStack
    have h := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
    exact (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ (by
      simpa [stackSlice] using eq ▸ h)

theorem copy4_image {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s) :
    Discv5.Copy.X86_64.ImageLoaded (childPC initial.rip .copy) (copy4Call initial ready s).mem := by
  have original := entry.copyImage
  unfold Discv5.Copy.X86_64.ImageLoaded Discv5.Copy.X86_64.memoryImage at original ⊢
  rw [← original]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply copy4_mem_frame entry zeroFacts facts
  all_goals
    intro hit
    have member : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
    have cp : (childCode initial .copy).Contains (childPC initial.rip .copy + BitVec.ofNat 64 i) :=
      Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)
    first
    | have ne : childCode initial .copy ≠ stack initial := by
        intro eq; have h := congrArg Region.size eq
        change Discv5.Copy.Image.x86_64.length = 192 at h
        simp [Discv5.Copy.Image.x86_64] at h
      exact entry.stackSeparate _ (List.mem_append_right _ member) ne _ hit cp
    | exact entry.portableSeparate (tableLoan initial) (by simp) (childCode initial .copy)
        (List.mem_append_right _ member) _ hit cp
    | exact entry.portableSeparate (refreshLoan initial) (by simp) (childCode initial .copy)
        (List.mem_append_right _ member) _ hit cp

theorem copy4_return_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ¬ (childCode initial .copy).Contains (sitePC initial.rip ⟨108, by decide⟩) := by
  intro hit
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨108, by decide⟩).toNat = initial.rip.toNat + 431 := by
    change (initial.rip + 431#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have base : (childPC initial.rip .copy).toNat = initial.rip.toNat - 8544 := by
    change (initial.rip - 8544#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 8544 ≤ initial.rip.toNat; omega)]
    rfl
  change (childPC initial.rip .copy).toNat ≤ (sitePC initial.rip ⟨108, by decide⟩).toNat ∧
    (sitePC initial.rip ⟨108, by decide⟩).toNat < (childPC initial.rip .copy).toNat + Discv5.Copy.Image.x86_64.length at hit
  rw [base, ret] at hit
  have size : Discv5.Copy.Image.x86_64.length = 9 := by decide +kernel
  omega

theorem copy4_entry {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s) (record : s.regs.rbp = recordBase initial) :
    Discv5.Copy.X86_64.Entry (copyAuthority g) (copy4Call initial ready s) := by
  have regs := copy4_registers entry zeroFacts facts record
  have slot := zero_slot_region entry zeroFacts
  have codeMember : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have stackMember : stack initial ∈ readRegions initial := by simp [readRegions]
  have payloadMember : recordPayload initial ∈ readRegions initial := by simp [readRegions]
  have tableMember : tableLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have destPart := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 144 (recordLength initial) (entry.recordBound.1) (by change 144 + recordLength initial ≤ 448; have h := entry.recordBound; omega)
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨108, by decide⟩) := by
    have h := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ callerMember) (show 431 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  have ce : Discv5.Copy.X86_64.code (copy4Call initial ready s) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (copy4Call initial ready s) = recordPayload initial := by
    simp [Discv5.Copy.X86_64.source, recordPayload, recordLength, regs]
  have de : Discv5.Copy.X86_64.destination (copy4Call initial ready s) = ⟨ready.regs.r12 + 144#64,recordLength initial⟩ := by
    simp [Discv5.Copy.X86_64.destination, recordLength, regs]
  have re : Discv5.Copy.X86_64.stack (copy4Call initial ready s) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  have src := entry.readValid _ payloadMember
  have dst : (⟨ready.regs.r12 + 144#64,recordLength initial⟩ : Region).Valid ∧ ∀ p, (⟨ready.regs.r12 + 144#64,recordLength initial⟩ : Region).Contains p → (tableLoan initial).Contains p := by
    refine ⟨?_, ?_⟩
    · simpa using destPart.1
    · intro p hp; exact slot.2 p (destPart.2 p (by simpa using hp))
  refine ⟨?_, regs.2.2.2.2.2.2, regs.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.2.2.2.2.1]; exact copy4_image entry zeroFacts facts
  · rw [ce]; exact entry.codeValid _ codeMember
  · rw [se]; exact src
  · rw [de]; exact dst.1
  · rw [re]; exact returnPart.1
  · rw [se, de]; intro p sp dp
    exact entry.portableSeparate (tableLoan initial) (by simp) (recordPayload initial)
      (List.mem_append_left _ (by simp)) p (dst.2 p dp) sp
  · rw [ce, de]; intro p cp dp
    exact entry.portableSeparate (tableLoan initial) (by simp) (childCode initial .copy)
      (List.mem_append_right _ codeMember) p (dst.2 p dp) cp
  · rw [re, de]; intro p rp dp
    exact entry.portableSeparate (tableLoan initial) (by simp) (stack initial)
      (List.mem_append_left _ (by simp)) p (dst.2 p dp) (returnPart.2 p rp)
  · rw [regs.2.2.2.1]
    have original := entry.stackAlign
    have low := entry.stackLower
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ initial.regs.rsp.toNat; omega)]
    change (initial.regs.rsp.toNat - 96) % 16 = 8
    omega
  · rw [copy4_return]; exact retPermit.2
  · rw [ce, copy4_return]; exact copy4_return_outside entry
  · rw [copy4_return]; exact retPermit.1
  · rw [ce]; intro p hp; exact (entry.codeGrant _ codeMember p hp).1
  · rw [se]; intro p hp; exact (entry.readGrant _ payloadMember p hp).1
  · rw [re]; intro p hp; exact (entry.readGrant _ stackMember p (returnPart.2 p hp)).1
  · rw [de]; intro p hp; exact (entry.writeGrant _ tableMember p (dst.2 p hp)).1

theorem copy4_completed {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s) (record : s.regs.rbp = recordBase initial) :
    ∃ (result : Cpu) (trace : List Discv5.Copy.X86_64.Observation) (events : List Access),
      Discv5.Copy.X86_64.Completed (copy4Call initial ready s) result trace ∧
      Replay initial.rip (continuation initial) (copy4Call initial ready s) events result ∧
      events.length = recordLength initial + 4 ∧ result.rip = sitePC initial.rip ⟨108, by decide⟩ ∧ result.ms = none ∧
      result.regs.rsp = initial.regs.rsp - 88#64 ∧
      Discv5.Copy.X86_64.readBytes result.mem (ready.regs.r12 + 144#64) (recordLength initial) =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (copy4Call initial ready s).mem (payloadBase initial) (recordLength initial)) := by
  have ce := copy4_entry entry zeroFacts facts record
  have regs := copy4_registers entry zeroFacts facts record
  obtain ⟨result, trace, complete, live, count⟩ := (X86_64.discv5_copy.equal.termination (copyAuthority g) _ ce).1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ ce complete
  have reference := X86_64.discv5_copy.equal.reference (copyAuthority g) _ _ _ ce complete
  have run := complete.1
  rw [regs.2.2.2.2.1] at run
  obtain ⟨events, lifted, length⟩ := inline_copy entry run
  have size : events.length = recordLength initial + 4 := by simp [length, count, regs.2.2.1, recordLength]
  have sp : result.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.2.1]; bv_decide
  refine ⟨result, trace, events, complete, lifted, size, abi.2.2.trans (copy4_return initial ready s), live, sp, ?_⟩
  simpa [regs.1, regs.2.1, regs.2.2.1, recordLength] using reference.1

theorem copy_keeps_record {g : Discv5.Copy.X86_64.Grants} {input output : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Discv5.Copy.X86_64.Entry g input)
    (complete : Discv5.Copy.X86_64.Completed input output trace) : output.regs.rbp = input.regs.rbp := by
  have h := (X86_64.discv5_copy.equal.abi g _ _ _ entry complete).1
  have reg := congrArg (fun c : Cpu => c.regs.rbp) h
  exact reg

theorem copy1_record {g : Grants} {initial ready final out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy1Call initial ready final) out trace)
    (record : final.regs.rbp = recordBase initial) : out.regs.rbp = recordBase initial := by
  have keep := copy_keeps_record (copy1_entry entry zeroFacts facts) complete
  by_cases zero : currentTimer initial ready final = 0#64 <;>
    simpa [copy1Call, copy1Arg3, copy1Arg2, copy1Arg1, timerReady, zero, timerUpdated,
      timerIncrement, timerZeroBranch, timerCompared, timerContext, slotFreshWrite, slotTimeWrite,
      slotTimeLoad, slotBucketWrite, slotMarkerWrite, wordStore, byteStore, addRegister, movePC,
      Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, record] using keep

theorem copy2_record {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy2Call initial out) result trace)
    (record : out.regs.rbp = recordBase initial) : result.regs.rbp = recordBase initial := by
  have keep := copy_keeps_record (copy2_entry entry zeroFacts facts) complete
  simpa [copy2Call, copy2Arg3, copy2Arg2, copy2Arg1, movePC, Cpu.push, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView_q, record] using keep

theorem copy3_record {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy3Call initial out) result trace)
    (record : out.regs.rbp = recordBase initial) : result.regs.rbp = recordBase initial := by
  have keep := copy_keeps_record (copy3_entry entry zeroFacts facts) complete
  simpa [copy3Call, copy3Arg3, copy3Arg2, copy3Arg1, movePC, Cpu.push, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView_q, record] using keep

theorem copy4_return_cursor {g : Grants} {initial ready s result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s) (record : s.regs.rbp = recordBase initial)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy4Call initial ready s) result trace)
    (live : result.ms = none) : Cursor initial ⟨108, by decide⟩ result := by
  have ce := copy4_entry entry zeroFacts facts record
  have regs := copy4_registers entry zeroFacts facts record
  refine ⟨complete.2.trans (copy4_return initial ready s), live, ?_⟩
  change memoryImage initial.rip result.mem = Image.x86_64
  rw [← entry.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)
  have slot := zero_slot_region entry zeroFacts
  have outside : ¬(Discv5.Copy.X86_64.destination (copy4Call initial ready s)).Contains
      (initial.rip + BitVec.ofNat 64 i) := by
    intro hit
    apply entry.portableSeparate (tableLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ _ pos
    apply slot.2
    have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 144 (recordLength initial) entry.recordBound.1 (by change 144 + recordLength initial ≤ 448; have h := entry.recordBound; omega)
    apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1, recordLength] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ outside]
  apply copy4_mem_frame entry zeroFacts facts
  · intro hit
    have ne : callerCode initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 449 = 192 at h; omega
    exact entry.stackSeparate _ (List.mem_append_right _ member) ne _ hit pos
  · intro hit
    exact entry.portableSeparate (tableLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ hit pos
  · intro hit
    exact entry.portableSeparate (refreshLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ hit pos

theorem copy4_slot {g : Grants} {initial ready s result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s)
    (record : s.regs.rbp = recordBase initial) {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy4Call initial ready s) result trace) :
    result.regs.r12 = ready.regs.r12 := by
  have keep := (X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _
    (copy4_entry entry zeroFacts facts record) complete).1
  have h := congrArg (fun c : Cpu => c.regs.r12) keep
  simpa [Discv5.Copy.X86_64.kept, copy4Call, copy4Arg, copy4Offset, addRegisters, fieldLoad3,
    fieldStore2, fieldLoad2, fieldStore1, fieldLoad1, wordStore, movePC, Cpu.push, Cpu.setRip,
    Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.slot] using h

def installReturn (initial result : Cpu) := movePC result .rax result.regs.r12 (sitePC initial.rip ⟨109, by decide⟩)
def installReleased (initial result : Cpu) := releaseFrame (installReturn initial result) (sitePC initial.rip ⟨110, by decide⟩)

theorem install_finish {g : Grants} {initial ready result : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨108, by decide⟩ result)
    (stack : result.regs.rsp = initial.regs.rsp - 88#64)
    (slot : result.regs.r12 = ready.regs.r12)
    (saved : ∀ i < 6, result.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (link : result.mem.readSize .q initial.regs.rsp = continuation initial) :
    ∃ events, Replay initial.rip (continuation initial) result events (finishState initial (installReleased initial result)) ∧
      (finishState initial (installReleased initial result)).regs.rax = ready.regs.r12 ∧
      (finishState initial (installReleased initial result)).regs.rsp = initial.regs.rsp + 8#64 ∧ events.length = 9 := by
  obtain ⟨move, mc⟩ := cursor.moveAt (j := ⟨109, by decide⟩) entry .rax .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨109, by decide⟩ (installReturn initial result) at mc
  have release := release_frame entry mc
  have sp : (installReleased initial result).regs.rsp = spillAddress initial 6 := by
    change result.regs.rsp + 40#64 = _
    rw [stack]
    change (initial.regs.rsp - 88#64) + 40#64 = initial.regs.rsp - 48#64
    bv_decide
  have zero : afterPop initial (installReleased initial result) 0 = installReleased initial result := by
    change {installReleased initial result with regs := {(installReleased initial result).regs with rsp := spillAddress initial 6}} = _
    rw [← sp]
  have endPath := finish entry release.2.live release.2.image saved link
  unfold installReleased at zero
  rw [zero] at endPath
  have regs := finish_registers initial (installReleased initial result)
  refine ⟨_, (move.append release.1).append endPath, ?_, regs.1, ?_⟩
  · simpa [installReleased, installReturn, releaseFrame, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q, slot] using regs.2.2.2.2.2.2.2
  · simp [popTrace]

end Discv5.NodeAdd.X86_64
