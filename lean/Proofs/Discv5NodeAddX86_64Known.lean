import Proofs.Discv5NodeAddX86_64EndpointFrame

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def knownState (initial found : Cpu) :=
  (findResultTest initial found).setRip (sitePC initial.rip ⟨30, by decide⟩)

def knownLoaded (initial found : Cpu) :=
  let s := knownState initial found
  movePC s .rcx (s.mem.readSize .q (s.regs.rbx + 72#64)) (sitePC initial.rip ⟨31, by decide⟩)

def knownCompared (initial found : Cpu) :=
  let s := knownLoaded initial found
  {s with
    flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.r12 + 112#64)) s.flags
    rip := sitePC initial.rip ⟨32, by decide⟩}

theorem known_compare {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) :
    ∃ trace, Replay initial.rip (continuation initial) found trace (knownCompared initial found) ∧
      Cursor initial ⟨32, by decide⟩ (knownCompared initial found) ∧ trace.length = 5 := by
  obtain ⟨before, _, _⟩ := find_result_test entry run equalDone done
  have branch := find_decision entry run equalDone done
  simp only [present, if_false] at branch
  have cursor : Cursor initial ⟨30, by decide⟩ (knownState initial found) := branch.2
  obtain ⟨load, loaded⟩ := cursor.loadAt (j := ⟨31, by decide⟩) entry .rcx
    {base := some .rbx, disp := 72} 4 (by decide +kernel) rfl (by decide +kernel)
  have address : ({base := some .rbx, disp := 72} : Ea).addr (knownState initial found)
      ((knownState initial found).rip + 4#64) = (knownState initial found).regs.rbx + 72#64 := by
    simp [Ea.addr, Ea.offset, Regs.get]
  rw [address] at load loaded
  change Cursor initial ⟨31, by decide⟩ (knownLoaded initial found) at loaded
  let s := knownLoaded initial found
  have live : s.ms = none := loaded.live
  have pc : s.rip = sitePC initial.rip ⟨31, by decide⟩ := loaded.pc
  have native : step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .r12, disp := 112}), 5⟩ s =
      {s with
        flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.r12 + 112#64)) s.flags
        rip := s.rip + 5#64} := by
    simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
      Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.offset, Regs.get]
  have effect : step (instructionAt ⟨31, by decide⟩) s = knownCompared initial found := by
    change step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .r12, disp := 112}), 5⟩ s = _
    rw [native, loaded.pc, site_add _ ⟨31, by decide⟩ ⟨32, by decide⟩ 5#64 (by decide +kernel)]
    rfl
  have obs : observe s (instructionAt ⟨31, by decide⟩) =
      ⟨sitePC initial.rip ⟨31, by decide⟩, 5, some (s.regs.r12 + 112#64, 8), none⟩ := by
    change (⟨s.rip, 5, some (({base := some .r12, disp := 112} : Ea).addr s (s.rip + 5#64), 8), none⟩ : Access) = _
    simp [Ea.addr, Ea.offset, Regs.get, pc]
  have compared := loaded.instruction entry effect obs
  exact ⟨_, ((before.append branch.1).append load).append compared, ⟨rfl, loaded.live, loaded.image⟩, by simp⟩

theorem known_incoming_sequence {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    (knownLoaded initial found).regs.rcx = BitVec.ofNat 64 enr.seq.toNat := by
  have regs := find_return_registers entry run equalDone done
  have word : found.mem.readSize .q (enrBase initial + 72#64) =
      initial.mem.readSize .q (enrBase initial + 72#64) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply (find_result_frame entry run equalDone done).2.2
    have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
    have pos := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 72+i < 128 by omega)
    have inside : (enrInput initial).Contains ((enrBase initial+72#64)+BitVec.ofNat 64 i) := by
      simpa [enrInput, BitVec.ofNat_add, BitVec.add_assoc] using pos
    exact (enr_outside entry inside).1
  simpa [knownLoaded, knownState, findResultTest, findResultMove, testRegister, movePC,
    Cpu.setRip, Regs.get, Regs.set, regs.2.1, word] using entry.sequence

theorem known_old_sequence {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (selected : findIndex initial enr = some i) :
    (knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64) =
      ((view initial).slots i).sequence := by
  have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selected
  have result := X86_64.discv5_node_find.equal.reference (findAuthority g) _ _ _ (find_entry entry run equalDone) done
  rw [find_result_original entry run equalDone] at result
  change found.regs.rax = ((findIndex initial enr).map (slotAddress (view initial))).getD 0 at result
  rw [selected] at result
  simp only [Option.map, Option.getD] at result
  have word : found.mem.readSize .q (slotAddress (view initial) i + 112#64) =
      initial.mem.readSize .q (slotAddress (view initial) i + 112#64) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    apply (find_result_frame entry run equalDone done).2.2
    intro hit
    have member : tableLoan initial ∈ readRegions initial := by simp [readRegions]
    have ne : tableLoan initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 442*448 = 192 at h; omega
    apply entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit
    unfold slotAddress view Discv5.Reference.NodeCount.slotAddress
    rw [BitVec.add_assoc, show (112#64 : Address) = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add]
    have bound : 448 * i + (112+j) < 442*448 := by omega
    have position := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) bound
    simpa only [tableLoan, Discv5.Reference.NodeCount.slotSize, BitVec.ofNat_add, BitVec.add_assoc] using position
  simpa [knownLoaded, knownState, findResultTest, findResultMove, testRegister, movePC,
    Cpu.setRip, Regs.get, Regs.set, result, word, view, slotView, slotAddress] using word

theorem known_branch_test (initial found : Cpu) :
    Cc.be.eval (knownCompared initial found).flags =
      decide ((knownLoaded initial found).regs.rcx.toNat ≤
        ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) := by
  let l := (knownLoaded initial found).regs.rcx
  let r := (knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)
  let f := (knownLoaded initial found).flags
  change ((Flags.sub .q l r f).cf || (Flags.sub .q l r f).zf) = decide (l.toNat ≤ r.toNat)
  have carry : (Flags.sub .q l r f).cf = decide (l.toNat < r.toNat) := by
    have mask (x : Address) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, mask]
  rw [carry, Discv5.IPLAN.X86_64.sub_zf_q]
  by_cases eq : l = r
  · simp only [eq, beq_self_eq_true, Bool.or_true, Nat.le_refl, decide_true]
  · have ne : l.toNat ≠ r.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    rw [beq_eq_false_iff_ne.mpr eq]
    by_cases less : l.toNat < r.toNat
    · simp [less, show l.toNat ≤ r.toNat by omega]
    · simp [less, show ¬ l.toNat ≤ r.toNat by omega]

theorem known_decision {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) :
    let s := knownCompared initial found
    let keep := (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat
    if keep then
      ∃ trace, Replay initial.rip (continuation initial) found trace (s.setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧
        Cursor initial ⟨109, by decide⟩ (s.setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧ trace.length = 6
    else
      ∃ trace, Replay initial.rip (continuation initial) found trace (s.setRip (sitePC initial.rip ⟨33, by decide⟩)) ∧
        Cursor initial ⟨33, by decide⟩ (s.setRip (sitePC initial.rip ⟨33, by decide⟩)) ∧ trace.length = 6 := by
  obtain ⟨trace, before, cursor, count⟩ := known_compare entry run equalDone done present
  dsimp only
  by_cases keep : (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat
  · simp only [keep, if_true]
    have test : Cc.be.eval (knownCompared initial found).flags = true := by rw [known_branch_test]; simp [keep]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨109, by decide⟩) entry .be 322 true 6
      (by decide +kernel) test (by decide +kernel)
    exact ⟨_, before.append path, finish, by simp [count]⟩
  · simp only [keep, if_false]
    have test : Cc.be.eval (knownCompared initial found).flags = false := by rw [known_branch_test]; simp [keep]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨33, by decide⟩) entry .be 322 false 6
      (by decide +kernel) test (by decide +kernel)
    exact ⟨_, before.append path, finish, by simp [count]⟩

def refreshStart (initial found : Cpu) :=
  (knownCompared initial found).setRip (sitePC initial.rip ⟨33, by decide⟩)
def refreshArg1 (initial found : Cpu) :=
  movePC (refreshStart initial found) .rdi (refreshStart initial found).regs.r15 (sitePC initial.rip ⟨34, by decide⟩)
def refreshArg2 (initial found : Cpu) :=
  movePC (refreshArg1 initial found) .rsi (refreshArg1 initial found).regs.rsp (sitePC initial.rip ⟨35, by decide⟩)
def refreshArg3 (initial found : Cpu) :=
  let s := refreshArg2 initial found
  movePC s .rdx ((s.mem.read (s.regs.r12 + 105#64)).zeroExtend 64) (sitePC initial.rip ⟨36, by decide⟩)
def refreshArg4 (initial found : Cpu) :=
  movePC (refreshArg3 initial found) .rcx (refreshArg3 initial found).regs.r12 (sitePC initial.rip ⟨37, by decide⟩)

theorem refresh_prepare {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64)
    (newer : ¬ (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) :
    ∃ path, Replay initial.rip (continuation initial) found path (refreshArg4 initial found) ∧
      Cursor initial ⟨37, by decide⟩ (refreshArg4 initial found) ∧ path.length = 10 := by
  have branch := known_decision entry run equalDone done present
  dsimp only at branch
  simp only [newer, if_false] at branch
  obtain ⟨before, path, cursor, pathLength⟩ := branch
  change Cursor initial ⟨33, by decide⟩ (refreshStart initial found) at cursor
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨34, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨34, by decide⟩ (refreshArg1 initial found) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨35, by decide⟩) entry .rsi .rsp 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨35, by decide⟩ (refreshArg2 initial found) at bc
  let s := refreshArg2 initial found
  have effect : step (instructionAt ⟨35, by decide⟩) s = refreshArg3 initial found := by
    change step ⟨.movx .zero .d .b .rdx (.mem {base := some .r12, disp := 105}), 6⟩ s = _
    have live : s.ms = none := bc.live
    have pc : s.rip = sitePC initial.rip ⟨35, by decide⟩ := bc.pc
    rw [step_movx_memsrc .zero .d .b .rdx _ live rfl, pc,
      site_add _ ⟨35, by decide⟩ ⟨36, by decide⟩ 6#64 (by decide +kernel)]
    simp [refreshArg3, movePC, Ea.addr, Ea.offset, Cpu.readMem, Mem.readSize, Mem.readN,
      Value.writeView, Value.zext, Value.trunc, Size.mask, Regs.get, BitVec.zeroExtend]
    change s.regs.set .rdx ((s.mem.read (s.regs.r12 + 105#64)).setWidth 64 &&& 255#64 &&& 4294967295#64) =
      s.regs.set .rdx ((s.mem.read (s.regs.r12 + 105#64)).setWidth 64) ∧ _
    constructor
    · congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have bound := (s.mem.read (s.regs.r12 + 105#64)).isLt
      have wide : (s.mem.read (s.regs.r12 + 105#64)).toNat < 2^64 := by omega
      rw [Nat.mod_eq_of_lt wide]
      have mask8 : 255 % 2^64 = 2^8-1 := by decide
      have mask32 : 4294967295 % 2^64 = 2^32-1 := by decide
      rw [mask8, mask32, Nat.and_two_pow_sub_one_of_lt_two_pow bound]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have observation : observe s (instructionAt ⟨35, by decide⟩) =
      ⟨sitePC initial.rip ⟨35, by decide⟩, 6, some (s.regs.r12 + 105#64, 1), none⟩ := by
    change (⟨s.rip, 6, some (({base := some .r12, disp := 105} : Ea).addr s (s.rip+6#64), 1), none⟩ : Access) = _
    have pc : s.rip = sitePC initial.rip ⟨35, by decide⟩ := bc.pc
    simp [Ea.addr, Ea.offset, Regs.get, pc]
  have c := bc.instruction entry effect observation
  have cc : Cursor initial ⟨36, by decide⟩ (refreshArg3 initial found) := ⟨rfl, bc.live, bc.image⟩
  obtain ⟨d, dc⟩ := cc.moveAt (j := ⟨37, by decide⟩) entry .rcx .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨37, by decide⟩ (refreshArg4 initial found) at dc
  exact ⟨_, (((path.append a).append b).append c).append d, dc, by simp [pathLength]⟩

def refreshFitsCall (initial found : Cpu) :=
  ((refreshArg4 initial found).push .q (sitePC initial.rip ⟨38, by decide⟩)).setRip (childPC initial.rip .fits)

theorem refresh_fits_target (base : Val) :
    sitePC base ⟨37, by decide⟩ + 5#64 + (-452 : Val) = childPC base .fits := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_refresh_fits_call {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64)
    (newer : ¬ (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) :
    Replay initial.rip (continuation initial) (refreshArg4 initial found)
      [observe (refreshArg4 initial found) (instructionAt ⟨37, by decide⟩)] (refreshFitsCall initial found) := by
  let i : Site := ⟨37, by decide⟩
  obtain ⟨_, _, start, _⟩ := refresh_prepare entry run equalDone done present newer
  have codeMember : childCode initial .fits ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .fits).Contains (childPC initial.rip .fits) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ codeMember) (show 0 < childExtent .fits by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .fits) = true :=
    (entry.codeGrant _ codeMember _ position).2
  have effect : step (instructionAt i) (refreshArg4 initial found) = refreshFitsCall initial found := by
    change step ⟨.call (.rel (-452)), 5⟩ (refreshArg4 initial found) = _
    have can : canonical ((refreshArg4 initial found).rip + 5#64 + (-452 : Val)) = true := by
      rw [start.pc, refresh_fits_target]
      exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ start.live can, start.pc, refresh_fits_target]
    have next : sitePC initial.rip ⟨37, by decide⟩ + 5#64 = sitePC initial.rip ⟨38, by decide⟩ := by
      apply site_add
      decide +kernel
    rw [next]
    rfl
  exact start.instruction entry effect rfl

theorem refresh_fits_registers {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    (refreshFitsCall initial found).regs.rdi = scratchBase initial ∧
    (refreshFitsCall initial found).regs.rsi = initial.regs.rsp - 88#64 ∧
    (refreshFitsCall initial found).regs.rdx = (found.mem.read (found.regs.rax + 105#64)).zeroExtend 64 ∧
    (refreshFitsCall initial found).regs.rcx = found.regs.rax ∧
    (refreshFitsCall initial found).regs.rsp = initial.regs.rsp - 96#64 ∧
    (refreshFitsCall initial found).rip = childPC initial.rip .fits := by
  have sp := (find_result_frame entry run equalDone done).2.1
  have regs := find_return_registers entry run equalDone done
  simp [refreshFitsCall, refreshArg4, refreshArg3, refreshArg2, refreshArg1, refreshStart,
    knownCompared, knownLoaded, knownState, findResultTest, findResultMove, testRegister, movePC,
    Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q,
    sp, regs.1, BitVec.sub_sub]

theorem refresh_fits_return (initial found : Cpu) :
    Discv5.IPFits.X86_64.returnPC (refreshFitsCall initial found) = sitePC initial.rip ⟨38, by decide⟩ := by
  unfold Discv5.IPFits.X86_64.returnPC refreshFitsCall
  change (((refreshArg4 initial found).mem.writeSize .q ((refreshArg4 initial found).regs.rsp - 8#64)
    (sitePC initial.rip ⟨38, by decide⟩)).readSize .q ((refreshArg4 initial found).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem refresh_fits_mem_outside {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    {p : Address} (outside : ¬(stack initial).Contains p) :
    (refreshFitsCall initial found).mem.read p = initial.mem.read p := by
  change (((refreshArg4 initial found).mem.writeSize .q ((refreshArg4 initial found).regs.rsp - 8#64) _).read p) = _
  have sp : (refreshArg4 initial found).regs.rsp = initial.regs.rsp - 88#64 := by
    change found.regs.rsp = _
    exact (find_result_frame entry run equalDone done).2.1
  rw [sp, BitVec.sub_sub]
  change ((found.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact (find_result_frame entry run equalDone done).2.2 p outside
  · intro j hj eq
    apply outside
    have h := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hj
    exact (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ (by
      simpa [stackSlice] using eq ▸ h)

theorem refresh_fits_scratch {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    {p : Address} (hp : (stackSlice initial 88 32).Contains p) :
    (refreshFitsCall initial found).mem.read p = child.mem.read p := by
  have findStable := (X86_64.discv5_node_find.equal.memorySafety (findAuthority g) _ _ _
    (find_entry entry run equalDone) done).2
  have equalStable := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _
    (equal_entry entry run)).1 final sites equalDone.1).1
  change (((refreshArg4 initial found).mem.writeSize .q ((refreshArg4 initial found).regs.rsp - 8#64) _).read p) = _
  have sp : (refreshArg4 initial found).regs.rsp = initial.regs.rsp - 88#64 :=
    (find_result_frame entry run equalDone done).2.1
  rw [sp, BitVec.sub_sub]
  change ((found.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [scratch_write entry hp]
  rw [findStable p (by rw [(find_regions entry run equalDone).2.2.2.2.2.1]; exact (scratch_disjoint entry hp).1)]
  change ((final.mem.writeSize .q ((findArg2 initial final).regs.rsp - 8#64) _).read p) = _
  have sp' : (findArg2 initial final).regs.rsp = initial.regs.rsp - 88#64 := by
    change final.regs.rsp = _
    exact equal_return_stack entry run equalDone
  rw [sp', BitVec.sub_sub]
  change ((final.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [scratch_write entry hp, equalStable]
  change ((child.mem.writeSize .q ((equalArg4 initial child).regs.rsp - 8#64) _).read p) = _
  rw [(equal_arguments entry run).2.2.2, BitVec.sub_sub]
  change ((child.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  exact scratch_write entry hp _ _

theorem refresh_fits_state {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.IPFits.X86_64.stateBase (refreshFitsCall initial found) = stateBase initial := by
  unfold Discv5.IPFits.X86_64.stateBase Discv5.IPFits.X86_64.context
  rw [(refresh_fits_registers entry run equalDone done).1]
  unfold stateBase
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply refresh_fits_mem_outside entry run equalDone done
  intro hit
  have member : scratch initial ∈ readRegions initial := by simp [readRegions]
  have ne : scratch initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 32 = 192 at h; omega
  apply entry.stackSeparate (scratch initial) (List.mem_append_left _ member) ne _ hit
  change (scratch initial).Contains (scratchBase initial + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 8+i < 32 by omega)

theorem refresh_fits_regions {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.IPFits.X86_64.callerCode (refreshFitsCall initial found) = childCode initial .fits ∧
    Discv5.IPFits.X86_64.lanCode (refreshFitsCall initial found) = lanCode initial ∧
    Discv5.IPFits.X86_64.prefixCode (refreshFitsCall initial found) = prefixCode initial ∧
    Discv5.IPFits.X86_64.contextLoan (refreshFitsCall initial found) = ⟨scratchBase initial + 8#64, 8⟩ ∧
    Discv5.IPFits.X86_64.candidateLoan (refreshFitsCall initial found) = stackSlice initial 80 24 ∧
    Discv5.IPFits.X86_64.policyLoan (refreshFitsCall initial found) = ⟨stateBase initial + 2056#64, 40⟩ ∧
    Discv5.IPFits.X86_64.tableLoan (refreshFitsCall initial found) = tableLoan initial ∧
    Discv5.IPFits.X86_64.stack (refreshFitsCall initial found) = stackSlice initial 192 96 ∧
    Discv5.IPFits.X86_64.returnSlot (refreshFitsCall initial found) = stackSlice initial 96 8 := by
  have regs := refresh_fits_registers entry run equalDone done
  have state := refresh_fits_state entry run equalDone done
  simp [Discv5.IPFits.X86_64.callerCode, Discv5.IPFits.X86_64.lanCode,
    Discv5.IPFits.X86_64.prefixCode, Discv5.IPFits.X86_64.contextLoan,
    Discv5.IPFits.X86_64.candidateLoan, Discv5.IPFits.X86_64.policyLoan,
    Discv5.IPFits.X86_64.tableLoan, Discv5.IPFits.X86_64.stack,
    Discv5.IPFits.X86_64.returnSlot, Discv5.IPFits.X86_64.context,
    Discv5.IPFits.X86_64.candidateBase, Discv5.IPFits.X86_64.tableBase,
    Discv5.IPFits.X86_64.slots, Discv5.IPFits.X86_64.stride,
    childCode, childExtent, lanCode, prefixCode, stackSlice, tableLoan, tableBase,
    regs, state, BitVec.sub_sub]
  bv_decide

theorem refresh_fits_stack_bounds {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    96 ≤ (refreshFitsCall initial found).regs.rsp.toNat ∧
      (refreshFitsCall initial found).regs.rsp.toNat % 16 = 8 := by
  have sp := (refresh_fits_registers entry run equalDone done).2.2.2.2.1
  have low := entry.stackLower
  rw [sp, BitVec.toNat_sub_of_le (by change 96 ≤ initial.regs.rsp.toNat; omega)]
  have align := entry.stackAlign
  simp only [BitVec.toNat_ofNat] at *
  omega

end Discv5.NodeAdd.X86_64
