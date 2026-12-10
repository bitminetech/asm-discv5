import Proofs.Discv5NodeAddX86_64EqualDecision

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

def differentState (initial final : Cpu) :=
  (resultTest initial final).setRip (sitePC initial.rip ⟨24, by decide⟩)
def findArg1 (initial final : Cpu) :=
  movePC (differentState initial final) .rdi (differentState initial final).regs.r15 (sitePC initial.rip ⟨25, by decide⟩)
def findArg2 (initial final : Cpu) :=
  movePC (findArg1 initial final) .rsi (findArg1 initial final).regs.rbx (sitePC initial.rip ⟨26, by decide⟩)

theorem find_prepare {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (different : final.regs.rax = 0#64) :
    ∃ events, Replay initial.rip (continuation initial) final events (findArg2 initial final) ∧
      Cursor initial ⟨26, by decide⟩ (findArg2 initial final) ∧ events.length = 6 := by
  obtain ⟨_, tested, _, _, _, testLength⟩ := equal_result_test entry run complete
  have branch := equal_decision entry run complete
  simp only [different, if_pos] at branch
  have cursor := branch.2
  change Cursor initial ⟨24, by decide⟩ (differentState initial final) at cursor
  have ⟨a, ac⟩ := cursor.moveAt (j := ⟨25, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨25, by decide⟩ (findArg1 initial final) at ac
  have ⟨b, bc⟩ := ac.moveAt (j := ⟨26, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨26, by decide⟩ (findArg2 initial final) at bc
  exact ⟨_, ((tested.append branch.1).append a).append b, bc, by simp [testLength]⟩

def findCallState (initial final : Cpu) : Cpu :=
  ((findArg2 initial final).push .q (sitePC initial.rip ⟨27, by decide⟩)).setRip (childPC initial.rip .find)

theorem find_target (base : Val) :
    sitePC base ⟨26, by decide⟩ + 5#64 + (-905 : Val) = childPC base .find := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_find_call {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (different : final.regs.rax = 0#64) :
    Replay initial.rip (continuation initial) (findArg2 initial final)
      [observe (findArg2 initial final) (instructionAt ⟨26, by decide⟩)] (findCallState initial final) := by
  let i : Site := ⟨26, by decide⟩
  obtain ⟨_, _, start, _⟩ := find_prepare entry run complete different
  have codeMember : childCode initial .find ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .find).Contains (childPC initial.rip .find) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ codeMember)
      (show 0 < childExtent .find by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .find) = true :=
    (entry.codeGrant _ codeMember _ position).2
  have effect : step (instructionAt i) (findArg2 initial final) = findCallState initial final := by
    change step ⟨.call (.rel (-905)), 5⟩ (findArg2 initial final) = _
    have can : canonical ((findArg2 initial final).rip + 5#64 + (-905 : Val)) = true := by
      rw [start.pc, find_target]
      exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ start.live can, start.pc, find_target]
    have next : sitePC initial.rip ⟨26, by decide⟩ + 5#64 = sitePC initial.rip ⟨27, by decide⟩ := by
      apply site_add
      decide +kernel
    rw [next]
    rfl
  exact start.instruction entry effect rfl

theorem find_call_registers {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    (findCallState initial final).regs.rdi = scratchBase initial ∧
    (findCallState initial final).regs.rsi = enrBase initial ∧
    (findCallState initial final).regs.rsp = initial.regs.rsp - 96#64 ∧
    (findCallState initial final).rip = childPC initial.rip .find := by
  have abi := X86_64.discv5_equal.equal.abi (equalAuthority g) _ _ _ (equal_entry entry run) complete
  have regs := endpoint_return_registers initial child run
  have rb : final.regs.rbx = enrBase initial := by
    calc
      final.regs.rbx = (equalCallState initial child).regs.rbx := abi.2.2.1.1
      _ = child.regs.rbx := rfl
      _ = enrBase initial := regs.2.1
  have r15 : final.regs.r15 = scratchBase initial := by
    calc
      final.regs.r15 = (equalCallState initial child).regs.r15 := abi.2.2.1.2.2.2.2.2
      _ = child.regs.r15 := rfl
      _ = scratchBase initial := regs.1
  have sp := equal_return_stack entry run complete
  simp [findCallState, findArg2, findArg1, differentState, resultTest, resultZero, resultMove,
    testRegister, zeroRegister, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView_q, rb, r15, sp, BitVec.sub_sub]

theorem find_call_return (initial final : Cpu) :
    Discv5.NodeFind.X86_64.continuation (findCallState initial final) = sitePC initial.rip ⟨27, by decide⟩ := by
  unfold Discv5.NodeFind.X86_64.continuation findCallState
  change (((findArg2 initial final).mem.writeSize .q ((findArg2 initial final).regs.rsp - 8#64)
    (sitePC initial.rip ⟨27, by decide⟩)).readSize .q ((findArg2 initial final).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem find_mem_outside {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    {p : Address} (outside : ¬(stack initial).Contains p) :
    (findCallState initial final).mem.read p = initial.mem.read p := by
  have memory := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _ (equal_entry entry run)).1 final sites complete.1).1
  change (((findArg2 initial final).mem.writeSize .q ((findArg2 initial final).regs.rsp - 8#64) _).read p) = _
  have sp : (findArg2 initial final).regs.rsp = initial.regs.rsp - 88#64 := by
    change final.regs.rsp = _
    exact equal_return_stack entry run complete
  rw [sp]
  simp only [BitVec.sub_sub]
  change ((final.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · rw [memory]
    exact equal_mem_outside entry run outside
  · intro j hj eq
    apply outside
    have h := slot_inside entry (n := 12) (by omega) (by omega) hj
    simpa [spillAddress] using eq ▸ h

theorem find_loaded {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    Discv5.NodeFind.X86_64.ImageLoaded (childPC initial.rip .find) (findCallState initial final).mem := by
  change Discv5.NodeFind.X86_64.memoryImage _ _ = _
  have loaded := entry.findImage
  change Discv5.NodeFind.X86_64.memoryImage _ _ = _ at loaded
  rw [← loaded]
  unfold Discv5.NodeFind.X86_64.memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [find_mem_outside entry run complete]
  intro inStack
  have member : childCode initial .find ∈ codeRegions initial := by simp [codeRegions]
  have ne : childCode initial .find ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change Discv5.NodeFind.Image.x86_64.length = 192 at h
    simp [Discv5.NodeFind.Image.x86_64] at h
  exact entry.stackSeparate (childCode initial .find) (List.mem_append_right _ member) ne _ inStack
    (Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))

theorem find_context_value {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    (findCallState initial final).mem.readSize .q (scratchBase initial + 8#64) = stateBase initial := by
  unfold stateBase
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply find_mem_outside entry run complete
  intro hit
  have member : scratch initial ∈ readRegions initial := by simp [readRegions]
  have ne : scratch initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change 32 = 192 at h
    omega
  apply entry.stackSeparate (scratch initial) (List.mem_append_left _ member) ne _ hit
  rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 8+i < 32 by omega)

theorem find_target_equal (base : Address) :
    Discv5.NodeFind.X86_64.target (childPC base .find) = childPC base .equal := by
  simp [Discv5.NodeFind.X86_64.target, childPC, childOffset, BitVec.sub_sub]

theorem find_equal_loaded {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    Discv5.Model.ByteEqual.X86_64.ImageLoaded (childPC initial.rip .equal) (findCallState initial final).mem := by
  intro site
  have loaded := entry.equalImage site
  rw [← loaded]
  unfold Discv5.Model.ByteEqual.X86_64.codeBytes
  apply List.map_congr_left
  intro i inRange
  rw [find_mem_outside entry run complete]
  intro inStack
  have member : childCode initial .equal ∈ codeRegions initial := by simp [codeRegions]
  have ne : childCode initial .equal ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change Discv5.Model.ByteEqual.Image.x86_64Bytes.length = 192 at h
    simp [Discv5.Model.ByteEqual.Image.x86_64Bytes] at h
  apply entry.stackSeparate (childCode initial .equal) (List.mem_append_right _ member) ne _ inStack
  have extent : ∀ site : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[site.val]! +
      Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len ≤ Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + i < _ by
    change Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + i < Discv5.Model.ByteEqual.Image.x86_64Bytes.length
    have h := extent site
    have q := List.mem_range.mp inRange
    omega)

theorem find_regions {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    Discv5.NodeFind.X86_64.callerCode (findCallState initial final) = childCode initial .find ∧
    Discv5.NodeFind.X86_64.calleeCode (findCallState initial final) = childCode initial .equal ∧
    Discv5.NodeFind.X86_64.contextLoan (findCallState initial final) = ⟨scratchBase initial + 8#64, 8⟩ ∧
    Discv5.NodeFind.X86_64.needleLoan (findCallState initial final) = ⟨enrBase initial, 32⟩ ∧
    Discv5.NodeFind.X86_64.tableLoan (findCallState initial final) = tableLoan initial ∧
    Discv5.NodeFind.X86_64.stack (findCallState initial final) = stackSlice initial 160 64 ∧
    Discv5.NodeFind.X86_64.returnSlot (findCallState initial final) = stackSlice initial 96 8 := by
  simp [Discv5.NodeFind.X86_64.callerCode, Discv5.NodeFind.X86_64.calleeCode,
    Discv5.NodeFind.X86_64.contextLoan, Discv5.NodeFind.X86_64.needleLoan,
    Discv5.NodeFind.X86_64.tableLoan, Discv5.NodeFind.X86_64.context,
    Discv5.NodeFind.X86_64.needle, Discv5.NodeFind.X86_64.table,
    Discv5.NodeFind.X86_64.stack, Discv5.NodeFind.X86_64.returnSlot,
    find_call_registers entry run complete, find_target_equal, find_context_value entry run complete,
    childCode, childExtent, tableLoan, tableBase, stackSlice, Discv5.NodeFind.slotCount,
    Discv5.NodeFind.slotSize, Discv5.NodeFind.nodesOffset, BitVec.sub_sub]

theorem find_code_separate {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    (childCode initial .equal).Disjoint (childCode initial .find) := by
  have low := entry.codeBelow
  have eqBase : (childPC initial.rip .equal).toNat = initial.rip.toNat - 8512 := by
    change (initial.rip - 8512#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 8512 ≤ initial.rip.toNat; omega)]
    rfl
  have findBase : (childPC initial.rip .find).toNat = initial.rip.toNat - 816 := by
    change (initial.rip - 816#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 816 ≤ initial.rip.toNat; omega)]
    rfl
  intro addr eqmem findmem
  change (childPC initial.rip .equal).toNat ≤ addr.toNat ∧
    addr.toNat < (childPC initial.rip .equal).toNat + Discv5.Model.ByteEqual.Image.x86_64Bytes.length at eqmem
  change (childPC initial.rip .find).toNat ≤ addr.toNat ∧
    addr.toNat < (childPC initial.rip .find).toNat + Discv5.NodeFind.Image.x86_64.length at findmem
  rw [eqBase] at eqmem
  rw [findBase] at findmem
  have size : Discv5.Model.ByteEqual.Image.x86_64Bytes.length < 7696 := by decide +kernel
  omega

theorem find_call_direction {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    (findCallState initial final).flags.df = false := by
  have abi := X86_64.discv5_equal.equal.abi (equalAuthority g) _ _ _ (equal_entry entry run) complete
  change final.flags.df = false
  exact abi.2.2.2.2.1.trans (equal_call_direction entry run)

theorem find_stack_lower {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    64 ≤ (findCallState initial final).regs.rsp.toNat := by
  rw [(find_call_registers entry run complete).2.2.1, BitVec.toNat_sub_of_le (by
    change 96 ≤ initial.regs.rsp.toNat
    have := entry.stackLower
    omega)]
  change 64 ≤ initial.regs.rsp.toNat - 96
  have := entry.stackLower
  omega

theorem find_stack_aligned {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    (findCallState initial final).regs.rsp.toNat % 16 = 8 := by
  rw [(find_call_registers entry run complete).2.2.1]
  have eq : (endpointCallState initial).regs.rsp = initial.regs.rsp - 96#64 := (endpoint_call_registers initial).2.2.1
  rw [← eq]
  exact endpoint_alignment entry

theorem find_return_separate {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ¬(childCode initial .find).Contains (sitePC initial.rip ⟨27, by decide⟩) ∧
    ¬(childCode initial .equal).Contains (sitePC initial.rip ⟨27, by decide⟩) := by
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨27, by decide⟩).toNat = initial.rip.toNat + 89 := by
    change (initial.rip + 89#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 89 < 2^64), Nat.mod_eq_of_lt (by omega : initial.rip.toNat + 89 < 2^64)]
  have fbase : (childPC initial.rip .find).toNat = initial.rip.toNat - 816 := by
    change (initial.rip - 816#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 816 ≤ initial.rip.toNat; omega)]
    rfl
  have ebase : (childPC initial.rip .equal).toNat = initial.rip.toNat - 8512 := by
    change (initial.rip - 8512#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 8512 ≤ initial.rip.toNat; omega)]
    rfl
  constructor
  · intro hit
    change (childPC initial.rip .find).toNat ≤ _ ∧ _ < (childPC initial.rip .find).toNat + Discv5.NodeFind.Image.x86_64.length at hit
    rw [fbase, ret] at hit
    have size : Discv5.NodeFind.Image.x86_64.length < 816 := by decide +kernel
    omega
  · intro hit
    change (childPC initial.rip .equal).toNat ≤ _ ∧ _ < (childPC initial.rip .equal).toNat + Discv5.Model.ByteEqual.Image.x86_64Bytes.length at hit
    rw [ebase, ret] at hit
    have size : Discv5.Model.ByteEqual.Image.x86_64Bytes.length < 8512 := by decide +kernel
    omega

theorem find_stack_return_separate {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    (stackSlice initial 160 64).Disjoint (stackSlice initial 96 8) := by
  have lower := entry.stackLower
  have a : (initial.regs.rsp - 160#64).toNat = initial.regs.rsp.toNat - 160 := by
    rw [BitVec.toNat_sub_of_le (by change 160 ≤ initial.regs.rsp.toNat; omega)]
    rfl
  have b : (initial.regs.rsp - 96#64).toNat = initial.regs.rsp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ initial.regs.rsp.toNat; omega)]
    rfl
  intro p hp hq
  change (initial.regs.rsp - 160#64).toNat ≤ p.toNat ∧ p.toNat < (initial.regs.rsp - 160#64).toNat + 64 at hp
  change (initial.regs.rsp - 96#64).toNat ≤ p.toNat ∧ p.toNat < (initial.regs.rsp - 96#64).toNat + 8 at hq
  rw [a] at hp
  rw [b] at hq
  omega

end Discv5.NodeAdd.X86_64
