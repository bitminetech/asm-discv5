import Proofs.Discv5NodeAddX86_64PublicCopy

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open Discv5.Bucket.X86_64 (offset_in) in
open Discv5.Zero.X86_64 in
private theorem zero_concrete {g : Discv5.Zero.X86_64.Grants} {s t : Cpu}
    {trace : List Discv5.Zero.X86_64.Observation}
    (entry : Discv5.Zero.X86_64.Entry g s) (done : Discv5.Zero.X86_64.Completed s t trace) :
    trace = Discv5.Zero.X86_64.callTrace s.rip s.regs.rdi s.regs.rsp s.regs.rsi.toNat := by
  have offsets : ∀ offset ∈ Discv5.Zero.X86_64.offsets, offset < image.length := by decide +kernel
  have expected : Discv5.Zero.X86_64.Completed s (afterCall s) (callTrace s.rip s.regs.rdi s.regs.rsp s.regs.rsi.toNat) := by
    refine ⟨replay s entry.live entry.forward entry.loaded entry.linkCanonical ?_ ?_ ?_, rfl⟩
    · intro offset member equal
      change Discv5.Zero.X86_64.continuation s = (codeExtent s).base + BitVec.ofNat 64 offset at equal
      exact entry.outside (equal ▸ offset_in entry.codeValid (offsets offset member))
    · intro i hi j hj equal
      exact entry.separateCode _ (offset_in entry.codeValid hj)
        (equal.symm ▸ offset_in entry.outputValid hi)
    · intro i hi j hj equal
      exact entry.separateReturn _ (offset_in entry.returnSlotValid hj)
        (equal.symm ▸ offset_in entry.outputValid hi)
  exact (done.1.unique expected.1 done.2 expected.2).2

theorem slot_test_exact {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨72, by decide⟩ ready) :
    Replay initial.rip (continuation initial) ready
      [event initial.rip ⟨72, by decide⟩, event initial.rip ⟨73, by decide⟩] (slotTested initial ready) ∧
      Cursor initial ⟨74, by decide⟩ (slotTested initial ready) := by
  obtain ⟨a, ac⟩ := start.zeroAt (j := ⟨73, by decide⟩) entry .rax 2 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨73, by decide⟩ (slotZeroed initial ready) at ac
  obtain ⟨b, bc, _⟩ := ac.testRegisterAt (j := ⟨74, by decide⟩) entry .r12 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨74, by decide⟩ (slotTested initial ready) at bc
  exact ⟨a.append b, bc⟩

theorem slot_decision_exact {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨72, by decide⟩ ready) :
    Replay initial.rip (continuation initial) ready
      [event initial.rip ⟨72, by decide⟩, event initial.rip ⟨73, by decide⟩, event initial.rip ⟨74, by decide⟩]
      ((slotTested initial ready).setRip (sitePC initial.rip (if ready.regs.r12 = 0#64 then ⟨109, by decide⟩ else ⟨75, by decide⟩))) ∧
      Cursor initial (if ready.regs.r12 = 0#64 then ⟨109, by decide⟩ else ⟨75, by decide⟩)
        ((slotTested initial ready).setRip (sitePC initial.rip (if ready.regs.r12 = 0#64 then ⟨109, by decide⟩ else ⟨75, by decide⟩))) := by
  obtain ⟨prior, cursor⟩ := slot_test_exact entry start
  obtain ⟨_, _, _, flag, _, _, _⟩ := start.slotTest entry
  by_cases zero : ready.regs.r12 = 0#64
  · simp only [zero, if_pos]
    have edge := cursor.branchAt (j := ⟨109, by decide⟩) entry .e 164 true 6 (by decide +kernel)
      (by change (slotTested initial ready).flags.zf = true; rw [flag]; simp [zero]) (by decide +kernel)
    exact ⟨prior.append edge.1, edge.2⟩
  · simp only [zero, if_false]
    have edge := cursor.branchAt (j := ⟨75, by decide⟩) entry .e 164 false 6 (by decide +kernel)
      (by change (slotTested initial ready).flags.zf = false; rw [flag]; simp [zero]) (by decide +kernel)
    exact ⟨prior.append edge.1, edge.2⟩

theorem zero_prepare_exact {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨72, by decide⟩ ready) (nonzero : ready.regs.r12 ≠ 0#64) :
    Replay initial.rip (continuation initial) ready
      [event initial.rip ⟨72, by decide⟩, event initial.rip ⟨73, by decide⟩, event initial.rip ⟨74, by decide⟩,
       event initial.rip ⟨75, by decide⟩, event initial.rip ⟨76, by decide⟩] (zeroArg2 initial ready) ∧
      Cursor initial ⟨77, by decide⟩ (zeroArg2 initial ready) := by
  obtain ⟨prior, cursor⟩ := slot_decision_exact entry start
  simp only [nonzero, if_false] at prior cursor
  change Cursor initial ⟨75, by decide⟩ (selectedSlotState initial ready) at cursor
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨76, by decide⟩) entry .rdi .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨76, by decide⟩ (zeroArg1 initial ready) at ac
  obtain ⟨b, bc⟩ := ac.immAt (j := ⟨77, by decide⟩) entry .rsi 448 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨77, by decide⟩ (zeroArg2 initial ready) at bc
  exact ⟨(prior.append a).append b, bc⟩

def zeroEvents (s : Cpu) (slot : Val) : List Access :=
  [event s.rip ⟨72, by decide⟩, event s.rip ⟨73, by decide⟩, event s.rip ⟨74, by decide⟩,
   event s.rip ⟨75, by decide⟩, event s.rip ⟨76, by decide⟩, callEvent s ⟨77, by decide⟩] ++
  (Discv5.Zero.X86_64.callTrace (childPC s.rip .zero) slot (s.regs.rsp-96#64) 448).map zeroAccess

theorem zero_return_exact {g : Grants} {initial ready final : Cpu}
    {trace : List Discv5.Zero.X86_64.Observation} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) (cursor : Cursor initial ⟨72, by decide⟩ ready)
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace) :
    Replay initial.rip (continuation initial) ready (zeroEvents initial ready.regs.r12) final := by
  obtain ⟨i, fit, slot⟩ := facts.slot
  have nonzero : ready.regs.r12 ≠ 0#64 := slot ▸ find_slot_nonzero entry fit
  obtain ⟨setup, setupCursor⟩ := zero_prepare_exact entry cursor nonzero
  have call := setupCursor.nativeZeroCall entry
  have regs := zero_call_registers facts
  have access : observe (zeroArg2 initial ready) (instructionAt ⟨77, by decide⟩) =
      callEvent initial ⟨77, by decide⟩ := by
    change (⟨(zeroArg2 initial ready).rip,5,none,some ((zeroCallState initial ready).regs.rsp,8)⟩ : Access) = _
    rw [setupCursor.pc, regs.2.2.1]
    rfl
  rw [access] at call
  have child := (zero_actual_granted entry facts complete).1
  have traceEq := zero_concrete (zero_entry entry facts) complete
  rw [traceEq, regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1] at child
  exact (setup.append call).append child

def slotTimeEvents (s : Cpu) (slot : Val) : List Access :=
  [⟨sitePC s.rip ⟨78, by decide⟩,5,none,some (slot + 104#64,1)⟩,
   ⟨sitePC s.rip ⟨79, by decide⟩,5,none,some (slot + 105#64,1)⟩,
   ⟨sitePC s.rip ⟨80, by decide⟩,4,some (scratchBase s + 24#64,8),none⟩,
   ⟨sitePC s.rip ⟨81, by decide⟩,5,none,some (slot + 120#64,8)⟩,
   ⟨sitePC s.rip ⟨82, by decide⟩,8,none,some (slot + 128#64,8)⟩]

def timerCompareEvents (s : Cpu) (slot : Val) : List Access :=
  slotTimeEvents s slot ++
    [⟨sitePC s.rip ⟨83, by decide⟩,4,some (scratchBase s + 8#64,8),none⟩,
     ⟨sitePC s.rip ⟨84, by decide⟩,8,some (stateBase s + 168#64,8),none⟩]

theorem slot_metadata_exact {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12) :
    Replay initial.rip (continuation initial) final
      [⟨sitePC initial.rip ⟨78, by decide⟩,5,none,some (ready.regs.r12 + 104#64,1)⟩,
       ⟨sitePC initial.rip ⟨79, by decide⟩,5,none,some (ready.regs.r12 + 105#64,1)⟩]
      (slotBucketWrite initial ready final) ∧
      Cursor initial ⟨80, by decide⟩ (slotBucketWrite initial ready final) := by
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
  exact ⟨a.append b, bc⟩

theorem slot_time_exact {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12) (base : final.regs.r15 = scratchBase initial) :
    Replay initial.rip (continuation initial) final (slotTimeEvents initial ready.regs.r12) (slotFreshWrite initial ready final) ∧
      Cursor initial ⟨83, by decide⟩ (slotFreshWrite initial ready final) := by
  obtain ⟨path, cursor⟩ := slot_metadata_exact entry facts complete live slot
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
  have base' : (slotBucketWrite initial ready final).regs.r15 = scratchBase initial := by
    simpa [slotBucketWrite, slotMarkerWrite, byteStore, Cpu.setRip] using base
  change Replay initial.rip (continuation initial) (slotBucketWrite initial ready final)
    [⟨sitePC initial.rip ⟨80, by decide⟩,4,some ((slotBucketWrite initial ready final).regs.r15 + 24#64,8),none⟩]
    (slotTimeLoad initial ready final) at load
  rw [base'] at load
  exact ⟨((path.append load).append a).append b, bc⟩

theorem timer_compare_exact {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12)
    (base : final.regs.r15 = scratchBase initial)
    (context : (timerContext initial ready final).regs.rcx = stateBase initial) :
    Replay initial.rip (continuation initial) final (timerCompareEvents initial ready.regs.r12) (timerCompared initial ready final) ∧
      Cursor initial ⟨85, by decide⟩ (timerCompared initial ready final) ∧
      (timerCompared initial ready final).flags.zf =
        ((timerContext initial ready final).mem.readSize .q ((timerContext initial ready final).regs.rcx + 168#64) == 0#64) := by
  obtain ⟨path, cursor⟩ := slot_time_exact entry facts complete live slot base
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
  have base' : (slotFreshWrite initial ready final).regs.r15 = scratchBase initial := by
    simpa [slotFreshWrite, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite,
      wordStore, byteStore, movePC, Cpu.setRip, Cpu.setReg, Regs.set] using base
  change Replay initial.rip (continuation initial) (slotFreshWrite initial ready final)
    [⟨sitePC initial.rip ⟨83, by decide⟩,4,some ((slotFreshWrite initial ready final).regs.r15 + 8#64,8),none⟩]
    (timerContext initial ready final) at load
  rw [base'] at load
  have stateAddress : a = stateBase initial + 168#64 := by simp only [a, t, context]
  change Replay initial.rip (continuation initial) (timerContext initial ready final)
    [⟨sitePC initial.rip ⟨84, by decide⟩,8,some (a,8),none⟩] (timerCompared initial ready final) at compare
  rw [stateAddress] at compare
  refine ⟨(path.append load).append compare, ⟨rfl, lc.live, lc.image⟩, ?_⟩
  have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [timerCompared, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, mask]

def timerEvents (s : Cpu) (slot : Val) : List Access :=
  timerCompareEvents s slot ++ [event s.rip ⟨85, by decide⟩] ++
    if nextRefresh s = 0#64 then
      [event s.rip ⟨86, by decide⟩, ⟨sitePC s.rip ⟨87, by decide⟩,7,none,some (stateBase s + 168#64,8)⟩]
    else []

theorem timer_ready_exact {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12)
    (base : final.regs.r15 = scratchBase initial)
    (context : (timerContext initial ready final).regs.rcx = stateBase initial) :
    Replay initial.rip (continuation initial) final (timerEvents initial ready.regs.r12) (timerReady initial ready final) ∧
      Cursor initial ⟨88, by decide⟩ (timerReady initial ready final) := by
  obtain ⟨path, cursor, flag⟩ := timer_compare_exact entry facts complete live slot base context
  by_cases zero : currentTimer initial ready final = 0#64
  · have edge := cursor.branchAt (j := ⟨86, by decide⟩) entry .ne 13 false 2 (by decide +kernel)
      (by change (!(timerCompared initial ready final).flags.zf) = false; rw [flag]; simp [currentTimer] at zero; simp [zero]) (by decide +kernel)
    have branchCursor : Cursor initial ⟨86, by decide⟩ (timerZeroBranch initial ready final) := edge.2
    obtain ⟨add, ac⟩ := branchCursor.addAt (j := ⟨87, by decide⟩) entry .rax 1000 6
      (by decide +kernel) (by decide +kernel)
    change Cursor initial ⟨87, by decide⟩ (timerIncrement initial ready final) at ac
    have address : ({base := some .rcx, disp := 168} : Ea).addr (timerIncrement initial ready final)
        ((timerIncrement initial ready final).rip + 7#64) = stateBase initial + 168#64 := by
      simp [Ea.addr, Ea.offset, Regs.get, timerIncrement, timerZeroBranch, timerCompared,
        addRegister, Cpu.setRip, Regs.set, context]
    obtain ⟨write, wc⟩ := ac.wordStoreAt (j := ⟨88, by decide⟩) entry .rax
      {base := some .rcx, disp := 168} (stateBase initial + 168#64) 7
      (by decide +kernel) rfl address (by decide +kernel) (refresh_word_outside entry)
    have old : currentTimer initial ready final = nextRefresh initial := timer_original entry facts complete base
    have disarmed : nextRefresh initial = 0#64 := old.symm.trans zero
    refine ⟨?_, ?_⟩
    · simpa only [timerEvents, disarmed, if_pos, List.append_assoc, timerReady, zero] using
        ((path.append edge.1).append add).append write
    · simpa only [timerReady, zero, if_pos] using wc
  · have edge := cursor.branchAt (j := ⟨88, by decide⟩) entry .ne 13 true 2 (by decide +kernel)
      (by change (!(timerCompared initial ready final).flags.zf) = true; rw [flag]; simp [currentTimer] at zero; simp [zero]) (by decide +kernel)
    have old : currentTimer initial ready final = nextRefresh initial := timer_original entry facts complete base
    have armed : nextRefresh initial ≠ 0#64 := fun eq => zero (old.trans eq)
    refine ⟨?_, ?_⟩
    · simpa only [timerEvents, armed, if_false, List.append_nil, timerReady, zero] using path.append edge.1
    · simpa only [timerReady, zero, if_false] using edge.2

theorem copy1_prepare_exact {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12)
    (base : final.regs.r15 = scratchBase initial) :
    Replay initial.rip (continuation initial) final
      (timerEvents initial ready.regs.r12 ++
        [event initial.rip ⟨88, by decide⟩, event initial.rip ⟨89, by decide⟩, event initial.rip ⟨90, by decide⟩])
      (copy1Arg3 initial ready final) ∧
      Cursor initial ⟨91, by decide⟩ (copy1Arg3 initial ready final) := by
  obtain ⟨path, cursor⟩ := timer_ready_exact entry facts complete live slot base
    (timer_context_pointer entry facts complete base)
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨89, by decide⟩) entry .rdi .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨89, by decide⟩ (copy1Arg1 initial ready final) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨90, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨90, by decide⟩ (copy1Arg2 initial ready final) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨91, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨91, by decide⟩ (copy1Arg3 initial ready final) at cc
  refine ⟨?_, cc⟩
  simpa only [List.append_assoc] using ((path.append a).append b).append c

theorem install_first_copy_exact {g : Grants} {initial ready prior final : Cpu}
    {zt : List Discv5.Zero.X86_64.Observation} {ct : List Discv5.Copy.X86_64.Observation}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready)
    (zeroDone : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) prior zt)
    (live : prior.ms = none) (slot : prior.regs.r12 = ready.regs.r12) (base : prior.regs.r15 = scratchBase initial)
    (facts : Copy1Ready initial ready prior)
    (copyDone : Discv5.Copy.X86_64.Completed (copy1Call initial ready prior) final ct) :
    Replay initial.rip (continuation initial) prior
      (timerEvents initial ready.regs.r12 ++
        [event initial.rip ⟨88, by decide⟩, event initial.rip ⟨89, by decide⟩, event initial.rip ⟨90, by decide⟩,
         callEvent initial ⟨91, by decide⟩] ++ copyEvents initial ready.regs.r12 (enrBase initial) 32) final := by
  obtain ⟨setup, cursor⟩ := copy1_prepare_exact entry zeroFacts zeroDone live slot base
  have call := native_copy1_call entry cursor
  have regs := copy1_registers facts
  have access : observe (copy1Arg3 initial ready prior) (instructionAt ⟨91, by decide⟩) =
      callEvent initial ⟨91, by decide⟩ := by
    change (⟨(copy1Arg3 initial ready prior).rip,5,none,some ((copy1Call initial ready prior).regs.rsp,8)⟩ : Access) = _
    rw [cursor.pc, regs.2.2.2.1]
    rfl
  rw [access] at call
  have child := (copy1_actual_granted entry zeroFacts facts copyDone).1
  have traceEq := copy_concrete (copy1_entry entry zeroFacts facts) copyDone
  rw [traceEq, regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1] at child
  simpa only [copyEvents, List.append_assoc] using (setup.append call).append child

def installEvents (s : Cpu) (slot : Val) : List Access :=
  zeroEvents s slot ++ timerEvents s slot ++
    [event s.rip ⟨88, by decide⟩, event s.rip ⟨89, by decide⟩,
      event s.rip ⟨90, by decide⟩, callEvent s ⟨91, by decide⟩] ++
    copyEvents s slot (enrBase s) 32 ++
    [event s.rip ⟨92, by decide⟩, event s.rip ⟨93, by decide⟩, event s.rip ⟨94, by decide⟩, callEvent s ⟨95, by decide⟩] ++
    copyEvents s (slot + 32#64) (enrBase s + 32#64) 33 ++
    [event s.rip ⟨96, by decide⟩, event s.rip ⟨97, by decide⟩, event s.rip ⟨98, by decide⟩, callEvent s ⟨99, by decide⟩] ++
    copyEvents s (slot + 72#64) (s.regs.rsp - 88#64) 32 ++
    fieldEvents s slot ++
    [event s.rip ⟨105, by decide⟩, event s.rip ⟨106, by decide⟩, callEvent s ⟨107, by decide⟩] ++
    copyEvents s (slot + 144#64) (payloadBase s) (recordLength s) ++
    [event s.rip ⟨108, by decide⟩, event s.rip ⟨109, by decide⟩] ++ returnEvents s

theorem public_install_events {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (slot : Val) : installEvents a slot = installEvents b slot := by
  have timer : nextRefresh a = nextRefresh b := same.refresh
  simp only [installEvents, zeroEvents, timerEvents, timerCompareEvents, slotTimeEvents, callEvent, copyEvents,
    fieldEvents, same.pc, same.sp, same.scratch, same.stateAddress, same.enrAddress, same.recordAddress,
    same.payloadAddress, same.payloadLength, public_return_events same, timer]

theorem native_install_exact {g : Grants} {initial child ready : Cpu}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (facts : ZeroReady initial ready) (cursor : Cursor initial ⟨72, by decide⟩ ready)
    (base : ready.regs.r15 = scratchBase initial) (source : ready.regs.rbx = enrBase initial)
    (record : ready.regs.rbp = recordBase initial)
    (prior : ∀ p, AboveFrame initial p → ready.mem.read p = child.mem.read p) :
    ∃ finished, Replay initial.rip (continuation initial) ready (installEvents initial ready.regs.r12) finished ∧
      finished.rip = continuation initial := by
  obtain ⟨zero, zeroTrace, zeroDone, _, _, alive, stack, slot12, _, _, reg15, regbx, regrbp, df, _⟩ := zero_completed entry facts
  have zeroRun := zero_return_exact entry facts cursor zeroDone
  have zeroSource : zero.regs.rbx = enrBase initial := regbx.trans source
  have zeroRecord : zero.regs.rbp = recordBase initial := regrbp.trans record
  have zeroScratch : zero.regs.r15 = scratchBase initial := reg15.trans base
  have facts1 := copy1_ready entry facts zeroDone slot12 zeroSource stack df alive
  obtain ⟨one, trace1, steps1, done1, run1, copyLength1, _, live1, _, _⟩ := copy1_completed entry facts facts1
  have run1' := install_first_copy_exact entry facts zeroDone alive slot12 zeroScratch facts1 done1
  have next1 := copy1_return_cursor entry facts facts1 done1 live1
  have facts2 := copy2_ready entry facts facts1 done1 live1
  have record1 := copy1_record entry facts facts1 done1 zeroRecord
  obtain ⟨two, trace2, steps2, done2, run2, copyLength2, _, live2, _, _⟩ := copy2_completed entry facts facts2
  have run2' := copy2_return_exact entry facts facts2 next1 done2
  have next2 := copy2_return_cursor entry facts facts2 done2 live2
  have facts3 := copy3_ready entry facts facts2 done2 live2
  have record2 := copy2_record entry facts facts2 done2 record1
  obtain ⟨three, trace3, steps3, done3, run3, copyLength3, _, live3, _, _⟩ := copy3_completed entry facts facts3
  have run3' := copy3_return_exact entry facts facts3 next2 done3
  have next3 := copy3_return_cursor entry facts facts3 done3 live3
  have facts4 := copy4_ready entry facts facts3 done3 live3
  have record3 := copy3_record entry facts facts3 done3 record2
  obtain ⟨four, trace4, steps4, done4, run4, copyLength4, _, live4, _, copiedPayload⟩ := copy4_completed entry facts facts4 record3
  have child4 := copy4_return_exact entry facts facts4 next3 record3 done4
  have next4 := copy4_return_cursor entry facts facts4 record3 done4 live4
  have saved := install_saved entry run facts facts1 facts2 facts3 facts4 record3 zeroDone done1 done2 done3 done4 prior
  have sp := (copy4_registers entry facts facts4 record3).2.2.2.1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ (copy4_entry entry facts facts4 record3) done4
  have fourthStack : four.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, sp]; bv_decide
  obtain ⟨finished, exit, rip⟩ := install_finish_exact entry next4 fourthStack saved.1 saved.2
  refine ⟨finished, ?_, rip⟩
  simpa only [installEvents, List.append_assoc] using
    (((((zeroRun.append run1').append run2').append run3').append child4).append exit)

end Discv5.NodeAdd.X86_64
