import Proofs.Discv5NodeAddX86_64FindLift

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem find_return_state {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    found.mem.readSize .q (scratchBase initial + 8#64) = stateBase initial := by
  unfold stateBase
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply (find_result_frame entry run equalDone done).2.2
  intro hit
  have member : scratch initial ∈ readRegions initial := by simp [readRegions]
  have ne : scratch initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change 32 = 192 at h
    omega
  apply entry.stackSeparate (scratch initial) (List.mem_append_left _ member) ne _ hit
  rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact offset_in (entry.readValid _ member) (show 8+i < 32 by omega)

theorem find_result_none {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    found.regs.rax = 0#64 ↔ findIndex initial enr = none := by
  have result := X86_64.discv5_node_find.equal.reference (findAuthority g) _ _ _ (find_entry entry run equalDone) done
  rw [find_result_original entry run equalDone] at result
  change found.regs.rax = ((findIndex initial enr).map (slotAddress (view initial))).getD 0 at result
  rw [result]
  exact find_none_iff entry


def absentState (initial found : Cpu) :=
  (findResultTest initial found).setRip (sitePC initial.rip ⟨43, by decide⟩)
def bucketArg1 (initial found : Cpu) :=
  movePC (absentState initial found) .rdi (stateBase initial) (sitePC initial.rip ⟨44, by decide⟩)
def bucketArg2 (initial found : Cpu) :=
  movePC (bucketArg1 initial found) .rsi (enrBase initial) (sitePC initial.rip ⟨45, by decide⟩)

theorem bucket_prepare {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (absent : findIndex initial enr = none) :
    ∃ trace, Replay initial.rip (continuation initial) found trace (bucketArg2 initial found) ∧
      Cursor initial ⟨45, by decide⟩ (bucketArg2 initial found) ∧ trace.length = 5 := by
  have zero : found.regs.rax = 0#64 := (find_result_none entry run equalDone done).2 absent
  obtain ⟨before, testCursor, flag⟩ := find_result_test entry run equalDone done
  have branch := find_decision entry run equalDone done
  simp only [zero, if_pos] at branch
  have cursor := branch.2
  change Cursor initial ⟨43, by decide⟩ (absentState initial found) at cursor
  have regs := find_return_registers entry run equalDone done
  have mem := find_return_state entry run equalDone done
  have address : ({base := some .r15, disp := 8} : Ea).addr (absentState initial found)
      ((absentState initial found).rip + 4#64) = scratchBase initial + 8#64 := by
    simp [Ea.addr, Ea.offset, absentState, findResultTest, findResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set, regs.1]
  obtain ⟨load, loaded⟩ := cursor.loadAt (j := ⟨44, by decide⟩) entry .rdi
    {base := some .r15, disp := 8} 4 (by decide +kernel) rfl (by decide +kernel)
  rw [address] at load loaded
  change found.mem.readSize .q (scratchBase initial + 8#64) = stateBase initial at mem
  have mem' : (absentState initial found).mem.readSize .q (scratchBase initial + 8#64) = stateBase initial := mem
  rw [mem'] at load loaded
  change Cursor initial ⟨44, by decide⟩ (bucketArg1 initial found) at loaded
  have bx : (bucketArg1 initial found).regs.get .rbx = enrBase initial := by
    simpa [bucketArg1, absentState, findResultTest, findResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set] using regs.2.1
  obtain ⟨move, next⟩ := loaded.moveAt (j := ⟨45, by decide⟩) entry .rsi .rbx 3
    (by decide +kernel) (by decide +kernel)
  rw [bx] at move next
  change Cursor initial ⟨45, by decide⟩ (bucketArg2 initial found) at next
  exact ⟨_, ((before.append branch.1).append load).append move, next, by simp⟩


def bucketCallState (initial found : Cpu) : Cpu :=
  ((bucketArg2 initial found).push .q (sitePC initial.rip ⟨46, by decide⟩)).setRip (childPC initial.rip .bucket)

theorem bucket_target (base : Val) :
    sitePC base ⟨45, by decide⟩ + 5#64 + (-1044 : Val) = childPC base .bucket := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_bucket_call {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (absent : findIndex initial enr = none) :
    Replay initial.rip (continuation initial) (bucketArg2 initial found)
      [observe (bucketArg2 initial found) (instructionAt ⟨45, by decide⟩)] (bucketCallState initial found) := by
  let i : Site := ⟨45, by decide⟩
  obtain ⟨_, _, start, _⟩ := bucket_prepare entry run equalDone done absent
  have codeMember : childCode initial .bucket ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .bucket).Contains (childPC initial.rip .bucket) := by
    have pos := offset_in (entry.codeValid _ codeMember) (show 0 < childExtent .bucket by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .bucket) = true :=
    (entry.codeGrant _ codeMember _ position).2
  have effect : step (instructionAt i) (bucketArg2 initial found) = bucketCallState initial found := by
    change step ⟨.call (.rel (-1044)), 5⟩ (bucketArg2 initial found) = _
    have can : canonical ((bucketArg2 initial found).rip + 5#64 + (-1044 : Val)) = true := by
      rw [start.pc, bucket_target]
      exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ start.live can, start.pc, bucket_target]
    have next : sitePC initial.rip ⟨45, by decide⟩ + 5#64 = sitePC initial.rip ⟨46, by decide⟩ := by
      apply site_add
      decide +kernel
    rw [next]
    rfl
  exact start.instruction entry effect rfl


theorem bucket_call_registers {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    (bucketCallState initial found).regs.rdi = stateBase initial ∧
    (bucketCallState initial found).regs.rsi = enrBase initial ∧
    (bucketCallState initial found).regs.rsp = initial.regs.rsp - 96#64 ∧
    (bucketCallState initial found).rip = childPC initial.rip .bucket := by
  have sp := (find_result_frame entry run equalDone done).2.1
  simp [bucketCallState, bucketArg2, bucketArg1, absentState, findResultTest, findResultMove,
    testRegister, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView_q, sp, BitVec.sub_sub]

theorem bucket_call_return (initial found : Cpu) :
    Discv5.Bucket.X86_64.continuation (bucketCallState initial found) = sitePC initial.rip ⟨46, by decide⟩ := by
  unfold Discv5.Bucket.X86_64.continuation bucketCallState
  change (((bucketArg2 initial found).mem.writeSize .q ((bucketArg2 initial found).regs.rsp - 8#64)
    (sitePC initial.rip ⟨46, by decide⟩)).readSize .q ((bucketArg2 initial found).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem bucket_mem_outside {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    {p : Address} (outside : ¬(stack initial).Contains p) :
    (bucketCallState initial found).mem.read p = initial.mem.read p := by
  change (((bucketArg2 initial found).mem.writeSize .q ((bucketArg2 initial found).regs.rsp - 8#64) _).read p) = _
  have sp : (bucketArg2 initial found).regs.rsp = initial.regs.rsp - 88#64 := by
    change found.regs.rsp = _
    exact (find_result_frame entry run equalDone done).2.1
  rw [sp]
  simp only [BitVec.sub_sub]
  change ((found.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact (find_result_frame entry run equalDone done).2.2 p outside
  · intro j hj eq
    apply outside
    have h := slot_inside entry (n := 12) (by omega) (by omega) hj
    simpa [Discv5.Bucket.X86_64.spillAddress] using eq ▸ h


theorem bucket_loaded {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.Bucket.X86_64.ImageLoaded (childPC initial.rip .bucket) (bucketCallState initial found).mem := by
  change Discv5.Bucket.X86_64.memoryImage _ _ = _
  have loaded := entry.bucketImage
  change Discv5.Bucket.X86_64.memoryImage _ _ = _ at loaded
  rw [← loaded]
  unfold Discv5.Bucket.X86_64.memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [bucket_mem_outside entry run equalDone done]
  intro inStack
  have member : childCode initial .bucket ∈ codeRegions initial := by simp [codeRegions]
  have ne : childCode initial .bucket ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change Discv5.Bucket.X86_64.image.length = 192 at h
    simp [Discv5.Bucket.X86_64.image] at h
  exact entry.stackSeparate (childCode initial .bucket) (List.mem_append_right _ member) ne _ inStack
    (offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))

theorem bucket_log_loaded {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.LogDistance.X86_64.ImageLoaded (logCode initial).base (bucketCallState initial found).mem := by
  change Discv5.LogDistance.X86_64.memoryImage _ _ = _
  have loaded := entry.logImage
  change Discv5.LogDistance.X86_64.memoryImage _ _ = _ at loaded
  rw [← loaded]
  unfold Discv5.LogDistance.X86_64.memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [bucket_mem_outside entry run equalDone done]
  intro inStack
  have member : logCode initial ∈ codeRegions initial := by simp [codeRegions]
  have ne : logCode initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change Discv5.LogDistance.X86_64.byteImage.length = 192 at h
    have neq : Discv5.LogDistance.X86_64.byteImage.length ≠ 192 := by decide +kernel
    exact neq h
  exact entry.stackSeparate (logCode initial) (List.mem_append_right _ member) ne _ inStack
    (offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))


theorem bucket_regions {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.Bucket.X86_64.callerCode (bucketCallState initial found) = childCode initial .bucket ∧
    Discv5.Bucket.X86_64.calleeCode (bucketCallState initial found) = logCode initial ∧
    Discv5.Bucket.X86_64.localId (bucketCallState initial found) = ⟨stateBase initial + 72#64, 32⟩ ∧
    Discv5.Bucket.X86_64.candidateId (bucketCallState initial found) = ⟨enrBase initial, 32⟩ ∧
    Discv5.Bucket.X86_64.stack (bucketCallState initial found) = stackSlice initial 160 64 ∧
    Discv5.Bucket.X86_64.returnSlot (bucketCallState initial found) = stackSlice initial 96 8 := by
  simp [Discv5.Bucket.X86_64.callerCode, Discv5.Bucket.X86_64.calleeCode,
    Discv5.Bucket.X86_64.localId, Discv5.Bucket.X86_64.candidateId,
    Discv5.Bucket.X86_64.stack, Discv5.Bucket.X86_64.returnSlot,
    bucket_call_registers entry run equalDone done, childCode, childExtent, logCode,
    stackSlice, BitVec.sub_sub]


theorem bucket_call_live {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    (bucketCallState initial found).ms = none ∧ (bucketCallState initial found).flags.df = false := by
  have abi := X86_64.discv5_node_find.equal.abi (findAuthority g) _ _ _ (find_entry entry run equalDone) done
  have running : found.ms = none := abi.2.2.2.2.2.2.2.2.1.trans (find_entry entry run equalDone).running
  have direction : found.flags.df = false := abi.2.2.2.2.2.2.2.2.2.1.trans (find_call_direction entry run equalDone)
  exact ⟨running, direction⟩

theorem bucket_stack_bounds {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    64 ≤ (bucketCallState initial found).regs.rsp.toNat ∧
      (bucketCallState initial found).regs.rsp.toNat % 16 = 8 := by
  have bucketSP := (bucket_call_registers entry run equalDone done).2.2.1
  have findSP := (find_call_registers entry run equalDone).2.2.1
  rw [bucketSP, ← findSP]
  exact ⟨find_stack_lower entry run equalDone, find_stack_aligned entry run equalDone⟩


theorem bucket_code_separate {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    (logCode initial).Disjoint (childCode initial .bucket) := by
  have low := entry.codeBelow
  have logBase : (logCode initial).base.toNat = initial.rip.toNat - 8464 := by
    change ((initial.rip - 880#64) - 7584#64).toNat = _
    rw [BitVec.sub_sub, BitVec.toNat_sub_of_le (by change 8464 ≤ initial.rip.toNat; omega)]
    rfl
  have bucketBase : (childPC initial.rip .bucket).toNat = initial.rip.toNat - 880 := by
    change (initial.rip - 880#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 880 ≤ initial.rip.toNat; omega)]
    rfl
  intro p left right
  change (logCode initial).base.toNat ≤ p.toNat ∧
    p.toNat < (logCode initial).base.toNat + Discv5.LogDistance.X86_64.byteImage.length at left
  change (childPC initial.rip .bucket).toNat ≤ p.toNat ∧
    p.toNat < (childPC initial.rip .bucket).toNat + Discv5.Bucket.X86_64.image.length at right
  rw [logBase] at left
  rw [bucketBase] at right
  have size : Discv5.LogDistance.X86_64.byteImage.length < 7584 := by decide +kernel
  omega


theorem bucket_return_separate {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ¬(childCode initial .bucket).Contains (sitePC initial.rip ⟨46, by decide⟩) ∧
    ¬(logCode initial).Contains (sitePC initial.rip ⟨46, by decide⟩) := by
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨46, by decide⟩).toNat = initial.rip.toNat + 164 := by
    change (initial.rip + 164#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 164 < 2^64), Nat.mod_eq_of_lt (by omega : initial.rip.toNat + 164 < 2^64)]
  have bbase : (childPC initial.rip .bucket).toNat = initial.rip.toNat - 880 := by
    change (initial.rip - 880#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 880 ≤ initial.rip.toNat; omega)]
    rfl
  have lbase : (logCode initial).base.toNat = initial.rip.toNat - 8464 := by
    change ((initial.rip - 880#64) - 7584#64).toNat = _
    rw [BitVec.sub_sub, BitVec.toNat_sub_of_le (by change 8464 ≤ initial.rip.toNat; omega)]
    rfl
  constructor
  · intro hit
    change (childPC initial.rip .bucket).toNat ≤ _ ∧ _ < (childPC initial.rip .bucket).toNat + Discv5.Bucket.X86_64.image.length at hit
    rw [bbase, ret] at hit
    have size : Discv5.Bucket.X86_64.image.length < 880 := by decide +kernel
    omega
  · intro hit
    change (logCode initial).base.toNat ≤ _ ∧ _ < (logCode initial).base.toNat + Discv5.LogDistance.X86_64.byteImage.length at hit
    rw [lbase, ret] at hit
    have size : Discv5.LogDistance.X86_64.byteImage.length < 8464 := by decide +kernel
    omega


theorem bucket_read_loans {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    (Discv5.Bucket.X86_64.localId (bucketCallState initial found)).Valid ∧
    (Discv5.Bucket.X86_64.candidateId (bucketCallState initial found)).Valid ∧
    Readable g (Discv5.Bucket.X86_64.localId (bucketCallState initial found)) ∧
    Readable g (Discv5.Bucket.X86_64.candidateId (bucketCallState initial found)) := by
  have regions := bucket_regions entry run equalDone done
  have stateMember : stateHeader initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have stateSlice := forward_slice (stateHeader initial) (entry.readValid _ stateMember) 72 32 (by omega) (by change 72+32 ≤ 2096; omega)
  have enrSlice := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by change 0+32 ≤ 128; omega)
  rw [regions.2.2.1, regions.2.2.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [stateHeader] using stateSlice.1
  · simpa [enrInput] using enrSlice.1
  · intro p hp
    exact entry.readGrant _ stateMember p (stateSlice.2 p (by simpa [stateHeader] using hp))
  · intro p hp
    exact entry.readGrant _ enrMember p (enrSlice.2 p (by simpa [enrInput] using hp))


theorem bucket_stack_canonical {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    canonical ((bucketCallState initial found).regs.rsp - 56#64) = true ∧
    canonical ((bucketCallState initial found).regs.rsp + 8#64) = true := by
  have stackMember : stack initial ∈ readRegions initial := by simp [readRegions]
  have valid := entry.readValid _ stackMember
  have one : (stack initial).Contains (initial.regs.rsp - 152#64) := by
    have h := offset_in valid (show 40 < 192 by omega)
    simpa [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using h
  have two : (stack initial).Contains (initial.regs.rsp - 88#64) := by
    have h := offset_in valid (show 104 < 192 by omega)
    simpa [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using h
  have r := bucket_call_registers entry run equalDone done
  rw [r.2.2.1]
  constructor
  · simp only [BitVec.sub_sub]
    exact (entry.readGrant _ stackMember _ one).2
  · have h : initial.regs.rsp - 96#64 + 8#64 = initial.regs.rsp - 88#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [h]
    exact (entry.readGrant _ stackMember _ two).2


theorem bucket_code_canonical {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    canonical (Discv5.Bucket.X86_64.target (childPC initial.rip .bucket)) = true ∧
    canonical (Discv5.Bucket.X86_64.target (childPC initial.rip .bucket) + 7#64) = true ∧
    canonical (Discv5.Bucket.X86_64.target (childPC initial.rip .bucket) + 40#64) = true ∧
    canonical (Discv5.Bucket.X86_64.resume (childPC initial.rip .bucket)) = true := by
  have logMember : logCode initial ∈ codeRegions initial := by simp [codeRegions]
  have bucketMember : childCode initial .bucket ∈ codeRegions initial := by simp [codeRegions]
  have logAt (i : Nat) (fit : i < Discv5.LogDistance.X86_64.byteImage.length) :
      canonical ((logCode initial).base + BitVec.ofNat 64 i) = true :=
    (entry.codeGrant _ logMember _ (offset_in (entry.codeValid _ logMember) fit)).2
  have bucketAt (i : Nat) (fit : i < Discv5.Bucket.X86_64.image.length) :
      canonical ((childCode initial .bucket).base + BitVec.ofNat 64 i) = true :=
    (entry.codeGrant _ bucketMember _ (offset_in (entry.codeValid _ bucketMember) fit)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [logCode] using logAt 0 (by decide +kernel)
  · simpa [logCode] using logAt 7 (by decide +kernel)
  · simpa [logCode] using logAt 40 (by decide +kernel)
  · simpa [childCode, Discv5.Bucket.X86_64.resume] using bucketAt 23 (by decide +kernel)

end Discv5.NodeAdd.X86_64
