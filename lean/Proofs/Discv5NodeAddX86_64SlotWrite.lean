import Proofs.Discv5NodeAddX86_64ZeroLift

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def byteStore (s : Cpu) (pc address : Address) (src : GPR) : Cpu :=
  {s with rip := pc, mem := s.mem.writeSize .b address (s.getReg .b src)}

theorem Cursor.byteStoreAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (src : GPR) (ea : Ea) (address : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .b (.mem ea) (.reg src), len⟩) (unlocked : ea.lock = false)
    (addressEq : ea.addr s (s.rip + BitVec.ofNat 64 len) = address)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (outside : ∀ k < Image.x86_64.length, initial.rip + BitVec.ofNat 64 k ≠ address) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i,len,none,some (address,1)⟩]
      (byteStore s (sitePC initial.rip j) address src) ∧
      Cursor initial j (byteStore s (sitePC initial.rip j) address src) := by
  have effect : step (instructionAt i) s = byteStore s (sitePC initial.rip j) address src := by
    rw [op, step_mov_mem_reg .b ea src start.live unlocked, addressEq, start.pc, site_add _ i j _ next]
    rfl
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i,len,none,some (address,1)⟩ := by
    rw [op]
    change (⟨s.rip,len,none,some (ea.addr s (s.rip+BitVec.ofNat 64 len),1)⟩ : Access) = _
    rw [addressEq, start.pc]
  refine ⟨start.instruction entry effect obs, ⟨rfl, start.live, ?_⟩⟩
  change memoryImage initial.rip (s.mem.writeSize .b address (s.getReg .b src)) = Image.x86_64
  rw [← start.image]
  unfold memoryImage
  apply List.map_congr_left
  intro k hk
  apply congrArg UInt8.ofBitVec
  change (s.mem.writeN address _ 1).read _ = _
  apply Discv5.Bucket.X86_64.writeN_outside
  intro z hz eq
  have zero : z = 0 := by omega
  subst z
  apply outside k (List.mem_range.mp hk)
  simpa using eq

def wordStore (s : Cpu) (pc address : Address) (src : GPR) : Cpu :=
  {s with rip := pc, mem := s.mem.writeSize .q address (s.getReg .q src)}

theorem Cursor.wordStoreAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (src : GPR) (ea : Ea) (address : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.mem ea) (.reg src), len⟩) (unlocked : ea.lock = false)
    (addressEq : ea.addr s (s.rip + BitVec.ofNat 64 len) = address)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (outside : ∀ k < Image.x86_64.length, ∀ z < 8, initial.rip + BitVec.ofNat 64 k ≠ address + BitVec.ofNat 64 z) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i,len,none,some (address,8)⟩]
      (wordStore s (sitePC initial.rip j) address src) ∧
      Cursor initial j (wordStore s (sitePC initial.rip j) address src) := by
  have effect : step (instructionAt i) s = wordStore s (sitePC initial.rip j) address src := by
    rw [op, step_mov_mem_reg .q ea src start.live unlocked, addressEq, start.pc, site_add _ i j _ next]
    rfl
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i,len,none,some (address,8)⟩ := by
    rw [op]
    change (⟨s.rip,len,none,some (ea.addr s (s.rip+BitVec.ofNat 64 len),8)⟩ : Access) = _
    rw [addressEq, start.pc]
  refine ⟨start.instruction entry effect obs, ⟨rfl, start.live, ?_⟩⟩
  change memoryImage initial.rip (s.mem.writeSize .q address (s.getReg .q src)) = Image.x86_64
  rw [← start.image]
  unfold memoryImage
  apply List.map_congr_left
  intro k hk
  apply congrArg UInt8.ofBitVec
  change (s.mem.writeN address _ 8).read _ = _
  apply Discv5.Bucket.X86_64.writeN_outside
  intro z hz eq
  exact outside k (List.mem_range.mp hk) z hz eq

theorem slot_byte_outside {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {off : Nat} (bound : off < 448) :
    ∀ k < Image.x86_64.length, initial.rip + BitVec.ofNat 64 k ≠ ready.regs.r12 + BitVec.ofNat 64 off := by
  intro k hi eq
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have code := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) hi
  have region := zero_slot_region entry facts
  have pos := Discv5.Bucket.X86_64.offset_in region.1 bound
  exact entry.portableSeparate (tableLoan initial) (by simp) (callerCode initial)
    (List.mem_append_right _ member) _ (region.2 _ pos) (eq ▸ code)

def slotMarkerWrite (initial ready final : Cpu) :=
  byteStore final (sitePC initial.rip ⟨79, by decide⟩) (ready.regs.r12 + 104#64) .r14
def slotBucketWrite (initial ready final : Cpu) :=
  byteStore (slotMarkerWrite initial ready final) (sitePC initial.rip ⟨80, by decide⟩) (ready.regs.r12 + 105#64) .r13

theorem slot_metadata_writes {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12) :
    ∃ events, Replay initial.rip (continuation initial) final events (slotBucketWrite initial ready final) ∧
      Cursor initial ⟨80, by decide⟩ (slotBucketWrite initial ready final) ∧ events.length = 2 := by
  have cursor := zero_return_cursor entry facts complete live
  have addr1 : ({base := some .r12, disp := 104} : Ea).addr final (final.rip+5#64) = ready.regs.r12 + 104#64 := by
    simp [Ea.addr, Ea.offset, Regs.get, slot]
  obtain ⟨a, ac⟩ := cursor.byteStoreAt (j := ⟨79, by decide⟩) entry .r14
    {base := some .r12, disp := 104} (ready.regs.r12 + 104#64) 5
    (by decide +kernel) rfl addr1 (by decide +kernel) (by simpa using slot_byte_outside entry facts (off:=104) (by decide))
  change Cursor initial ⟨79, by decide⟩ (slotMarkerWrite initial ready final) at ac
  have addr2 : ({base := some .r12, disp := 105} : Ea).addr (slotMarkerWrite initial ready final)
      ((slotMarkerWrite initial ready final).rip+5#64) = ready.regs.r12 + 105#64 := by
    simp [Ea.addr, Ea.offset, Regs.get, slotMarkerWrite, byteStore, slot]
  obtain ⟨b, bc⟩ := ac.byteStoreAt (j := ⟨80, by decide⟩) entry .r13
    {base := some .r12, disp := 105} (ready.regs.r12 + 105#64) 5
    (by decide +kernel) rfl addr2 (by decide +kernel) (by simpa using slot_byte_outside entry facts (off:=105) (by decide))
  exact ⟨_, a.append b, bc, by simp⟩

theorem slot_word_outside {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {off : Nat} (bound : off + 8 ≤ 448) :
    ∀ k < Image.x86_64.length, ∀ z < 8,
      initial.rip + BitVec.ofNat 64 k ≠ (ready.regs.r12 + BitVec.ofNat 64 off) + BitVec.ofNat 64 z := by
  intro k hk z hz
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slot_byte_outside entry facts (by omega) k hk

def slotTimeLoad (initial ready final : Cpu) :=
  let s := slotBucketWrite initial ready final
  movePC s .rax (s.mem.readSize .q (s.regs.r15 + 24#64)) (sitePC initial.rip ⟨81, by decide⟩)
def slotTimeWrite (initial ready final : Cpu) :=
  wordStore (slotTimeLoad initial ready final) (sitePC initial.rip ⟨82, by decide⟩) (ready.regs.r12 + 120#64) .rax
def slotFreshWrite (initial ready final : Cpu) :=
  wordStore (slotTimeWrite initial ready final) (sitePC initial.rip ⟨83, by decide⟩) (ready.regs.r12 + 128#64) .rax

theorem slot_time_writes {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12) :
    ∃ events, Replay initial.rip (continuation initial) final events (slotFreshWrite initial ready final) ∧
      Cursor initial ⟨83, by decide⟩ (slotFreshWrite initial ready final) ∧ events.length = 5 := by
  obtain ⟨events, path, cursor, count⟩ := slot_metadata_writes entry facts complete live slot
  obtain ⟨load, lc⟩ := cursor.loadAt (j := ⟨81, by decide⟩) entry .rax {base := some .r15, disp := 24} 4
    (by decide +kernel) rfl (by decide +kernel)
  have address : ({base := some .r15, disp := 24} : Ea).addr (slotBucketWrite initial ready final)
      ((slotBucketWrite initial ready final).rip + 4#64) = (slotBucketWrite initial ready final).regs.r15 + 24#64 := by
    simp [Ea.addr, Ea.offset, Regs.get]
  rw [address] at load lc
  change Cursor initial ⟨81, by decide⟩ (slotTimeLoad initial ready final) at lc
  have at120 : ({base := some .r12, disp := 120} : Ea).addr (slotTimeLoad initial ready final)
      ((slotTimeLoad initial ready final).rip + 5#64) = ready.regs.r12 + 120#64 := by
    simp [Ea.addr, Ea.offset, Regs.get, slotTimeLoad, slotBucketWrite, slotMarkerWrite, wordStore, byteStore,
      movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q, slot]
  obtain ⟨a, ac⟩ := lc.wordStoreAt (j := ⟨82, by decide⟩) entry .rax
    {base := some .r12, disp := 120} (ready.regs.r12 + 120#64) 5
    (by decide +kernel) rfl at120 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=120) (by decide))
  change Cursor initial ⟨82, by decide⟩ (slotTimeWrite initial ready final) at ac
  have at128 : ({base := some .r12, disp := 128} : Ea).addr (slotTimeWrite initial ready final)
      ((slotTimeWrite initial ready final).rip + 8#64) = ready.regs.r12 + 128#64 := by
    simp [Ea.addr, Ea.offset, Regs.get, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite,
      wordStore, byteStore, movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q, slot]
  obtain ⟨b, bc⟩ := ac.wordStoreAt (j := ⟨83, by decide⟩) entry .rax
    {base := some .r12, disp := 128} (ready.regs.r12 + 128#64) 8
    (by decide +kernel) rfl at128 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=128) (by decide))
  exact ⟨_, ((path.append load).append a).append b, bc, by simp [count]⟩

def timerContext (initial ready final : Cpu) :=
  let s := slotFreshWrite initial ready final
  movePC s .rcx (s.mem.readSize .q (s.regs.r15 + 8#64)) (sitePC initial.rip ⟨84, by decide⟩)
def timerCompared (initial ready final : Cpu) : Cpu :=
  let s := timerContext initial ready final
  {s with
    rip := sitePC initial.rip ⟨85, by decide⟩
    flags := Flags.sub .q (s.mem.readSize .q (s.regs.rcx + 168#64)) 0 s.flags}

theorem timer_compare {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12) :
    ∃ events, Replay initial.rip (continuation initial) final events (timerCompared initial ready final) ∧
      Cursor initial ⟨85, by decide⟩ (timerCompared initial ready final) ∧
      (timerCompared initial ready final).flags.zf =
        ((timerContext initial ready final).mem.readSize .q ((timerContext initial ready final).regs.rcx + 168#64) == 0#64) ∧ events.length = 7 := by
  obtain ⟨events, path, cursor, count⟩ := slot_time_writes entry facts complete live slot
  obtain ⟨load, lc⟩ := cursor.loadAt (j := ⟨84, by decide⟩) entry .rcx {base := some .r15, disp := 8} 4
    (by decide +kernel) rfl (by decide +kernel)
  have address : ({base := some .r15, disp := 8} : Ea).addr (slotFreshWrite initial ready final)
      ((slotFreshWrite initial ready final).rip + 4#64) = (slotFreshWrite initial ready final).regs.r15 + 8#64 := by
    simp [Ea.addr, Ea.offset, Regs.get]
  rw [address] at load lc
  change Cursor initial ⟨84, by decide⟩ (timerContext initial ready final) at lc
  let t := timerContext initial ready final
  let a := t.regs.rcx + 168#64
  have effective : ({base := some .rcx, disp := 168} : Ea).addr t (t.rip+8#64) = a := by simp [a, Ea.addr, Ea.offset, Regs.get]
  have effect : step (instructionAt ⟨84, by decide⟩) t = timerCompared initial ready final := by
    change step ⟨.bin .cmp .q (.mem {base := some .rcx, disp := 168}) (.imm 0), 8⟩ t = _
    rw [step_cmp_mem_imm .q _ 0 lc.live rfl, effective, lc.pc, site_add _ ⟨84, by decide⟩ ⟨85, by decide⟩ 8#64 (by decide +kernel)]
    simp [timerCompared, t, a, Cpu.setFlags, Cpu.setRip, Value.trunc_q]
  have obs : observe t (instructionAt ⟨84, by decide⟩) = ⟨sitePC initial.rip ⟨84, by decide⟩,8,some (a,8),none⟩ := by
    change (⟨t.rip,8,some (({base := some .rcx, disp := 168} : Ea).addr t (t.rip+8#64),8),none⟩ : Access) = _
    rw [effective, lc.pc]
  have compare := lc.instruction entry effect obs
  refine ⟨_, (path.append load).append compare, ⟨rfl, lc.live, lc.image⟩, ?_, by simp [count]⟩
  have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [timerCompared, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, mask]

def currentTimer (initial ready final : Cpu) : Address :=
  (timerContext initial ready final).mem.readSize .q ((timerContext initial ready final).regs.rcx + 168#64)

theorem timer_decision {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12) :
    if currentTimer initial ready final = 0#64 then
      ∃ events, Replay initial.rip (continuation initial) final events
        ((timerCompared initial ready final).setRip (sitePC initial.rip ⟨86, by decide⟩)) ∧
        Cursor initial ⟨86, by decide⟩ ((timerCompared initial ready final).setRip (sitePC initial.rip ⟨86, by decide⟩)) ∧ events.length = 8
    else
      ∃ events, Replay initial.rip (continuation initial) final events
        ((timerCompared initial ready final).setRip (sitePC initial.rip ⟨88, by decide⟩)) ∧
        Cursor initial ⟨88, by decide⟩ ((timerCompared initial ready final).setRip (sitePC initial.rip ⟨88, by decide⟩)) ∧ events.length = 8 := by
  obtain ⟨events, path, cursor, flag, count⟩ := timer_compare entry facts complete live slot
  by_cases zero : currentTimer initial ready final = 0#64
  · simp only [zero, if_pos]
    have edge := cursor.branchAt (j := ⟨86, by decide⟩) entry .ne 13 false 2 (by decide +kernel)
      (by change (!(timerCompared initial ready final).flags.zf) = false; rw [flag]; simp [currentTimer] at zero; simp [zero]) (by decide +kernel)
    exact ⟨_, path.append edge.1, edge.2, by simp [count]⟩
  · simp only [zero, if_false]
    have edge := cursor.branchAt (j := ⟨88, by decide⟩) entry .ne 13 true 2 (by decide +kernel)
      (by change (!(timerCompared initial ready final).flags.zf) = true; rw [flag]; simp [currentTimer] at zero; simp [zero]) (by decide +kernel)
    exact ⟨_, path.append edge.1, edge.2, by simp [count]⟩

theorem refresh_word_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ∀ k < Image.x86_64.length, ∀ z < 8,
      initial.rip + BitVec.ofNat 64 k ≠ (stateBase initial + 168#64) + BitVec.ofNat 64 z := by
  intro k hk z hz eq
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have code := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) hk
  have region : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have byte := Discv5.Bucket.X86_64.offset_in (entry.writeValid _ region) hz
  exact entry.portableSeparate (refreshLoan initial) (by simp) (callerCode initial)
    (List.mem_append_right _ member) _ byte (eq ▸ code)

def timerZeroBranch (initial ready final : Cpu) :=
  (timerCompared initial ready final).setRip (sitePC initial.rip ⟨86, by decide⟩)
def timerIncrement (initial ready final : Cpu) :=
  addRegister (timerZeroBranch initial ready final) .rax 1000 (sitePC initial.rip ⟨87, by decide⟩)
def timerUpdated (initial ready final : Cpu) :=
  wordStore (timerIncrement initial ready final) (sitePC initial.rip ⟨88, by decide⟩)
    (stateBase initial + 168#64) .rax
def timerReady (initial ready final : Cpu) :=
  if currentTimer initial ready final = 0#64 then timerUpdated initial ready final
  else (timerCompared initial ready final).setRip (sitePC initial.rip ⟨88, by decide⟩)

theorem timer_ready {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12)
    (context : (timerContext initial ready final).regs.rcx = stateBase initial) :
    ∃ events, Replay initial.rip (continuation initial) final events (timerReady initial ready final) ∧
      Cursor initial ⟨88, by decide⟩ (timerReady initial ready final) ∧ events.length ≤ 10 := by
  have branch := timer_decision entry facts complete live slot
  by_cases zero : currentTimer initial ready final = 0#64
  · simp only [zero, if_pos] at branch
    obtain ⟨events, path, cursor, count⟩ := branch
    change Cursor initial ⟨86, by decide⟩ (timerZeroBranch initial ready final) at cursor
    obtain ⟨add, ac⟩ := cursor.addAt (j := ⟨87, by decide⟩) entry .rax 1000 6
      (by decide +kernel) (by decide +kernel)
    change Cursor initial ⟨87, by decide⟩ (timerIncrement initial ready final) at ac
    have address : ({base := some .rcx, disp := 168} : Ea).addr (timerIncrement initial ready final)
        ((timerIncrement initial ready final).rip + 7#64) = stateBase initial + 168#64 := by
      simp [Ea.addr, Ea.offset, Regs.get, timerIncrement, timerZeroBranch, timerCompared,
        addRegister, Cpu.setRip, Regs.set, context]
    obtain ⟨write, wc⟩ := ac.wordStoreAt (j := ⟨88, by decide⟩) entry .rax
      {base := some .rcx, disp := 168} (stateBase initial + 168#64) 7
      (by decide +kernel) rfl address (by decide +kernel) (refresh_word_outside entry)
    refine ⟨(events ++ [event initial.rip ⟨86, by decide⟩]) ++ [⟨sitePC initial.rip ⟨87, by decide⟩, 7, none, some (stateBase initial + 168#64, 8)⟩], ?_, ?_, by simp [count]⟩
    · simpa [timerReady, zero] using (path.append add).append write
    · simpa [timerReady, zero] using wc
  · simp only [zero, if_false] at branch
    obtain ⟨events, path, cursor, count⟩ := branch
    refine ⟨events, ?_, ?_, by omega⟩
    · simpa [timerReady, zero] using path
    · simpa [timerReady, zero] using cursor

theorem slot_byte_in_table {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {off : Nat} (bound : off < 448) :
    (tableLoan initial).Contains (ready.regs.r12 + BitVec.ofNat 64 off) := by
  have region := zero_slot_region entry facts
  exact region.2 _ (Discv5.Bucket.X86_64.offset_in region.1 bound)

theorem slot_store_frame {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) (p : Address) (outside : ¬(tableLoan initial).Contains p)
    {off width : Nat} (bound : off+width ≤ 448) (memory : Mem) (value : Val) :
    (memory.writeN (ready.regs.r12 + BitVec.ofNat 64 off) value width).read p = memory.read p := by
  apply Discv5.Bucket.X86_64.writeN_outside
  intro i hi eq
  apply outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  exact eq ▸ slot_byte_in_table entry facts (by omega : off+i < 448)

theorem slot_fresh_frame {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    {p : Address} (outsideTable : ¬(tableLoan initial).Contains p)
    (outsideStack : ¬(stack initial).Contains p) :
    (slotFreshWrite initial ready final).mem.read p = initial.mem.read p := by
  have slot := zero_slot_region entry facts
  have regs := zero_call_registers facts
  have outsideOutput : ¬(Discv5.Zero.X86_64.outputExtent (zeroCallState initial ready)).Contains p := by
    intro hit; apply outsideTable; apply slot.2
    simpa [Discv5.Zero.X86_64.outputExtent, regs.1, regs.2.1] using hit
  have nozero := (X86_64.discv5_zero.equal.memorySafety (zeroAuthority g) _ _ _ (zero_entry entry facts) complete).2 p outsideOutput
  have noStack := zero_mem_outside entry facts outsideStack
  change (((((final.mem.writeN (ready.regs.r12 + 104#64) _ 1).writeN (ready.regs.r12 + 105#64) _ 1).writeN
    (ready.regs.r12 + 120#64) _ 8).writeN (ready.regs.r12 + 128#64) _ 8).read p) = _
  rw [slot_store_frame entry facts p outsideTable (off:=128) (width:=8) (by decide),
    slot_store_frame entry facts p outsideTable (off:=120) (width:=8) (by decide),
    slot_store_frame entry facts p outsideTable (off:=105) (width:=1) (by decide),
    slot_store_frame entry facts p outsideTable (off:=104) (width:=1) (by decide), nozero, noStack]

theorem slot_fresh_scratch_word {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    {off : Nat} (bound : off+8 ≤ 32) :
    (slotFreshWrite initial ready final).mem.readSize .q (scratchBase initial + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (scratchBase initial + BitVec.ofNat 64 off) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply slot_fresh_frame entry facts complete
  · intro hit
    have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
    have pos := Discv5.Bucket.X86_64.offset_in (entry.readValid _ scratchMember) (show off+i < 32 by omega)
    apply entry.portableSeparate (tableLoan initial) (by simp) (scratch initial)
      (List.mem_append_left _ (by simp)) _ hit
    simpa [scratch, BitVec.add_assoc, ← BitVec.ofNat_add] using pos
  · intro hit
    have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
    have ne : scratch initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 32 = 192 at h; omega
    apply entry.stackSeparate _ (List.mem_append_left _ scratchMember) ne _ hit
    have pos := Discv5.Bucket.X86_64.offset_in (entry.readValid _ scratchMember) (show off+i < 32 by omega)
    simpa [scratch, BitVec.add_assoc, ← BitVec.ofNat_add] using pos

theorem timer_context_pointer {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (base : final.regs.r15 = scratchBase initial) :
    (timerContext initial ready final).regs.rcx = stateBase initial := by
  have word := slot_fresh_scratch_word entry facts complete (off:=8) (by decide)
  change (slotFreshWrite initial ready final).mem.readSize .q (scratchBase initial + 8#64) = stateBase initial at word
  have r15 : (slotFreshWrite initial ready final).regs.r15 = scratchBase initial := by
    simpa [slotFreshWrite, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite,
      wordStore, byteStore, movePC, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q] using base
  change (slotFreshWrite initial ready final).mem.readSize .q
    ((slotFreshWrite initial ready final).regs.r15 + 8#64) = stateBase initial
  rw [r15, word]

theorem refresh_in_header {g : Grants} {initial : Cpu} (entry : Entry g initial enr) {a : Address}
    (inside : (refreshLoan initial).Contains a) : (stateHeader initial).Contains a := by
  have stable : (refreshLoan initial).base.toNat = (stateBase initial).toNat+168 := by
    have extent := entry.stateExtent
    change (stateBase initial+168#64).toNat = (stateBase initial).toNat+168
    rw [BitVec.toNat_add, show (168#64).toNat=168 from rfl, Nat.mod_eq_of_lt (by omega)]
  change (refreshLoan initial).base.toNat≤a.toNat ∧ a.toNat<(refreshLoan initial).base.toNat+8 at inside
  change (stateBase initial).toNat≤a.toNat ∧ a.toNat<(stateBase initial).toNat+2096
  rw [stable] at inside
  omega

theorem refresh_table_apart {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    (refreshLoan initial).Disjoint (tableLoan initial) := by
  intro a timer table
  have early := (refresh_in_header entry timer).2
  have late := table.1
  have span := entry.stateExtent
  change a.toNat < (stateBase initial).toNat+2096 at early
  change (stateBase initial+2096#64).toNat ≤ a.toNat at late
  rw [BitVec.toNat_add, show (2096#64).toNat=2096 from rfl, Nat.mod_eq_of_lt (by omega)] at late
  omega

theorem slot_fresh_timer_word {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace) :
    (slotFreshWrite initial ready final).mem.readSize .q (stateBase initial+168#64) =
      initial.mem.readSize .q (stateBase initial+168#64) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  have refreshMember : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have timer := Discv5.Bucket.X86_64.offset_in (entry.writeValid _ refreshMember) hi
  apply slot_fresh_frame entry facts complete
  · exact refresh_table_apart entry _ timer
  · intro stackHit
    have headerMember : stateHeader initial ∈ readRegions initial := by simp [readRegions]
    have ne : stateHeader initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 2096 = 192 at h; omega
    exact entry.stackSeparate _ (List.mem_append_left _ headerMember) ne _ stackHit
      (refresh_in_header entry timer)

theorem timer_original {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (base : final.regs.r15 = scratchBase initial) :
    currentTimer initial ready final = initial.mem.readSize .q (stateBase initial+168#64) := by
  have context := timer_context_pointer entry facts complete base
  change (slotFreshWrite initial ready final).mem.readSize .q
    ((timerContext initial ready final).regs.rcx+168#64) = _
  rw [context, slot_fresh_timer_word entry facts complete]

theorem slot_fresh_bucket_frame {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {p : Address} (outside : ¬(tableLoan initial).Contains p) :
    (slotFreshWrite initial ready final).mem.read p = (slotBucketWrite initial ready final).mem.read p := by
  change (((slotBucketWrite initial ready final).mem.writeN (ready.regs.r12 + 120#64) _ 8).writeN
    (ready.regs.r12 + 128#64) _ 8).read p = _
  rw [slot_store_frame entry facts p outside (off:=128) (width:=8) (by decide),
    slot_store_frame entry facts p outside (off:=120) (width:=8) (by decide)]

theorem slot_bucket_scratch_word {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    {off : Nat} (bound : off+8 ≤ 32) :
    (slotBucketWrite initial ready final).mem.readSize .q (scratchBase initial + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (scratchBase initial + BitVec.ofNat 64 off) := by
  rw [← slot_fresh_scratch_word entry facts complete bound]
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  symm
  apply slot_fresh_bucket_frame entry facts
  intro hit
  have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
  have pos := Discv5.Bucket.X86_64.offset_in (entry.readValid _ scratchMember) (show off+i < 32 by omega)
  apply entry.portableSeparate (tableLoan initial) (by simp) (scratch initial)
    (List.mem_append_left _ (by simp)) _ hit
  simpa [scratch, BitVec.add_assoc, ← BitVec.ofNat_add] using pos

theorem timer_increment_value {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (base : final.regs.r15 = scratchBase initial) :
    (timerIncrement initial ready final).regs.rax = initial.mem.readSize .q (scratchBase initial+24#64) + 1000#64 := by
  have word := slot_bucket_scratch_word entry facts complete (off:=24) (by decide)
  change (slotBucketWrite initial ready final).mem.readSize .q (scratchBase initial+24#64) = _ at word
  have r15 : (slotBucketWrite initial ready final).regs.r15 = scratchBase initial := by
    simpa [slotBucketWrite, slotMarkerWrite, byteStore] using base
  have load : (slotTimeLoad initial ready final).regs.rax = initial.mem.readSize .q (scratchBase initial+24#64) := by
    change (slotBucketWrite initial ready final).mem.readSize .q
      ((slotBucketWrite initial ready final).regs.r15+24#64) = _
    rw [r15, word]
  have carry : (timerCompared initial ready final).regs.rax = (slotTimeLoad initial ready final).regs.rax := by
    simp [timerCompared, timerContext, slotFreshWrite, slotTimeWrite, wordStore, movePC,
      Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q]
  simp [timerIncrement, timerZeroBranch, addRegister, Cpu.setRip, Regs.get, Regs.set, carry, load]

theorem timer_ready_value {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (base : final.regs.r15 = scratchBase initial) :
    (timerReady initial ready final).mem.readSize .q (stateBase initial+168#64) =
      if initial.mem.readSize .q (stateBase initial+168#64) = 0#64 then
        initial.mem.readSize .q (scratchBase initial+24#64) + 1000#64
      else initial.mem.readSize .q (stateBase initial+168#64) := by
  have old := timer_original entry facts complete base
  have value := timer_increment_value entry facts complete base
  by_cases zero : initial.mem.readSize .q (stateBase initial+168#64) = 0#64
  · have cond : currentTimer initial ready final = 0#64 := old.trans zero
    simp only [zero, if_pos, timerReady, cond]
    change ((timerIncrement initial ready final).mem.writeSize .q (stateBase initial+168#64)
      ((timerIncrement initial ready final).getReg .q .rax)).readSize .q (stateBase initial+168#64) = _
    rw [Discv5.Bucket.X86_64.read_write_word]
    simpa [Cpu.getReg, Regs.get, Value.trunc_q] using value
  · have cond : currentTimer initial ready final ≠ 0#64 := by rw [old]; exact zero
    simp only [zero, if_false, timerReady, cond]
    change (slotFreshWrite initial ready final).mem.readSize .q (stateBase initial+168#64) = _
    exact slot_fresh_timer_word entry facts complete

end Discv5.NodeAdd.X86_64
