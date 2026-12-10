import Proofs.Discv5NodeAddX86_64PublicRouting

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

theorem public_known_sequence {ga gb : Grants} {a b ua ub ta tb fa fb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (selectedA : findIndex a left = some i) (selectedB : findIndex b right = some i) :
    ((knownLoaded a fa).regs.rcx.toNat ≤
      ((knownLoaded a fa).mem.readSize .q ((knownLoaded a fa).regs.r12 + 112#64)).toNat) ↔
    ((knownLoaded b fb).regs.rcx.toNat ≤
      ((knownLoaded b fb).mem.readSize .q ((knownLoaded b fb).regs.r12 + 112#64)).toNat) := by
  have range : i < 442 := find_in_range (table := view a) (record := decodedRecord a left) selectedA
  have slot := same.slots i range
  rw [known_incoming_sequence entryA runA equalA findA, known_incoming_sequence entryB runB equalB findB,
    known_old_sequence entryA runA equalA findA selectedA, known_old_sequence entryB runB equalB findB selectedB,
    same.sequence, slot.sequence]

theorem public_refresh_fits_child {ga gb : Grants} {a b ua ub ta tb fa fb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (selectedA : findIndex a left = some i) (selectedB : findIndex b right = some i) :
    Discv5.IPFits.X86_64.PublicEq (refreshFitsCall a fa) (refreshFitsCall b fb) := by
  have ra := refresh_fits_registers entryA runA equalA findA
  have rb := refresh_fits_registers entryB runB equalB findB
  have selectedA' := refresh_selected_bucket entryA runA equalA findA selectedA
  have selectedB' := refresh_selected_bucket entryB runB equalB findB selectedB
  have range : i < 442 := find_in_range (table := view a) (record := decodedRecord a left) selectedA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ra.2.2.2.2.2, rb.2.2.2.2.2, same.pc]
  · rw [ra.2.2.2.2.1, rb.2.2.2.2.1, same.sp]
  · rw [refresh_fits_return, refresh_fits_return, same.pc]
  · simp only [Discv5.IPFits.X86_64.context, ra.1, rb.1, same.scratch]
  · rw [refresh_fits_state entryA runA equalA findA, refresh_fits_state entryB runB equalB findB,
      same.stateAddress]
  · simp only [Discv5.IPFits.X86_64.candidateBase, ra.2.1, rb.2.1, same.sp]
  · rw [refresh_fits_policy entryA runA equalA findA, refresh_fits_policy entryB runB equalB findB, same.policy]
  · rw [refresh_candidate entryA runA equalA findA, refresh_candidate entryB runB equalB findB]
    exact congrArg (fun x => subnetEndpoint x.2) (public_endpoint_agrees entryA entryB same)
  · rw [ra.2.2.1, rb.2.2.1, selectedA'.2, selectedB'.2, (same.slots i range).bucket]
  · rw [ra.2.2.2.1, rb.2.2.2.1, selectedA'.1, selectedB'.1, public_slot_address same]
  · intro j fit
    rw [refresh_slot entryA runA equalA findA fit, refresh_slot entryB runB equalB findB fit]
    have slot := same.slots j fit
    rw [public_slot_address same, slot.marker, slot.bucket, slot.endpoint]

def knownCompareEvents (s : Cpu) (i : Nat) : List Access :=
  [event s.rip ⟨27, by decide⟩, event s.rip ⟨28, by decide⟩, event s.rip ⟨29, by decide⟩,
   ⟨sitePC s.rip ⟨30, by decide⟩,4,some (enrBase s + 72#64,8),none⟩,
   ⟨sitePC s.rip ⟨31, by decide⟩,5,some (slotAddress (view s) i + 112#64,8),none⟩]

theorem public_known_compare_events {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (i : Nat) : knownCompareEvents a i = knownCompareEvents b i := by
  simp only [knownCompareEvents, same.pc, same.enrAddress, public_slot_address same]

theorem known_compare_exact {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i) :
    Replay initial.rip (continuation initial) found (knownCompareEvents initial i) (knownCompared initial found) ∧
      Cursor initial ⟨32, by decide⟩ (knownCompared initial found) := by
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
  have regs := find_return_registers entry run equalDone done
  have foundSlot := (refresh_selected_bucket entry run equalDone done selected).1
  have bx : (knownState initial found).regs.rbx = enrBase initial := by
    simpa [knownState, findResultTest, findResultMove, testRegister, movePC, Cpu.setRip, Regs.get, Regs.set] using regs.2.1
  have slot : s.regs.r12 = slotAddress (view initial) i := by
    simpa [s, knownLoaded, knownState, findResultTest, findResultMove, testRegister, movePC,
      Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q] using foundSlot
  change Replay initial.rip (continuation initial) (knownState initial found)
    [⟨sitePC initial.rip ⟨30, by decide⟩, 4, some ((knownState initial found).regs.rbx + 72#64,8), none⟩]
    (knownLoaded initial found) at load
  rw [bx] at load
  change Replay initial.rip (continuation initial) (knownLoaded initial found)
    [⟨sitePC initial.rip ⟨31, by decide⟩, 5, some (s.regs.r12 + 112#64,8), none⟩]
    (knownCompared initial found) at compared
  rw [slot] at compared
  refine ⟨?_, ⟨rfl, loaded.live, loaded.image⟩⟩
  simpa only [knownCompareEvents, List.append_assoc] using
    ((before.append branch.1).append load).append compared

theorem known_decision_exact {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i) :
    let keep := (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat
    let site : Site := if keep then ⟨109, by decide⟩ else ⟨33, by decide⟩
    let next := (knownCompared initial found).setRip (sitePC initial.rip site)
    Replay initial.rip (continuation initial) found
      (knownCompareEvents initial i ++ [event initial.rip ⟨32, by decide⟩]) next ∧ Cursor initial site next := by
  obtain ⟨before, cursor⟩ := known_compare_exact entry run equalDone done present selected
  dsimp only
  by_cases keep : (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat
  · simp only [keep, if_true]
    have test : Cc.be.eval (knownCompared initial found).flags = true := by rw [known_branch_test]; simp [keep]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨109, by decide⟩) entry .be 322 true 6
      (by decide +kernel) test (by decide +kernel)
    exact ⟨before.append path, finish⟩
  · simp only [keep, if_false]
    have test : Cc.be.eval (knownCompared initial found).flags = false := by rw [known_branch_test]; simp [keep]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨33, by decide⟩) entry .be 322 false 6
      (by decide +kernel) test (by decide +kernel)
    exact ⟨before.append path, finish⟩

theorem known_retained_exact {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i)
    (older : (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) :
    ∃ finished, Replay initial.rip (continuation initial) found
      (knownCompareEvents initial i ++ [event initial.rip ⟨32, by decide⟩, event initial.rip ⟨109, by decide⟩] ++
        returnEvents initial) finished ∧ finished.rip = continuation initial := by
  have branch := known_decision_exact entry run equalDone done present selected
  dsimp only at branch
  simp only [older, if_true] at branch
  obtain ⟨path, cursor⟩ := branch
  let s := (knownCompared initial found).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
    intro p hp
    exact found_above entry run equalDone done hp
  have saved := saved_from_above entry run prior
  have sp : s.regs.rsp = initial.regs.rsp - 88#64 := (find_result_frame entry run equalDone done).2.1
  obtain ⟨finished, execution, rip⟩ := finish_exact entry cursor sp saved.1 saved.2
  refine ⟨finished, ?_, rip⟩
  simpa only [List.append_assoc] using path.append execution

def refreshPrepareEvents (s : Cpu) (i : Nat) : List Access :=
  knownCompareEvents s i ++
    [event s.rip ⟨32, by decide⟩, event s.rip ⟨33, by decide⟩, event s.rip ⟨34, by decide⟩,
     ⟨sitePC s.rip ⟨35, by decide⟩,6,some (slotAddress (view s) i + 105#64,1),none⟩,
     event s.rip ⟨36, by decide⟩]

theorem refresh_prepare_exact {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i)
    (newer : ¬ (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) :
    Replay initial.rip (continuation initial) found (refreshPrepareEvents initial i) (refreshArg4 initial found) ∧
      Cursor initial ⟨37, by decide⟩ (refreshArg4 initial found) := by
  have branch := known_decision_exact entry run equalDone done present selected
  dsimp only at branch
  simp only [newer, if_false] at branch
  obtain ⟨path, cursor⟩ := branch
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
  have foundSlot := (refresh_selected_bucket entry run equalDone done selected).1
  have slot : s.regs.r12 = slotAddress (view initial) i := by
    simpa [s, refreshArg2, refreshArg1, refreshStart, knownCompared, knownLoaded, knownState,
      findResultTest, findResultMove, testRegister, movePC, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
      Value.writeView_q] using foundSlot
  rw [slot] at c
  refine ⟨?_, dc⟩
  simpa only [refreshPrepareEvents, List.append_assoc] using (((path.append a).append b).append c).append d

def refreshPrelude (s : Cpu) (i : Nat) : List Access :=
  refreshPrepareEvents s i ++ [⟨sitePC s.rip ⟨37, by decide⟩,5,none,some (s.regs.rsp-96#64,8)⟩]

theorem refresh_fits_prelude {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i)
    (newer : ¬ (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) :
    Replay initial.rip (continuation initial) found (refreshPrelude initial i) (refreshFitsCall initial found) := by
  have setup := refresh_prepare_exact entry run equalDone done present selected newer
  have call := native_refresh_fits_call entry run equalDone done present newer
  have access : observe (refreshArg4 initial found) (instructionAt ⟨37, by decide⟩) =
      ⟨sitePC initial.rip ⟨37, by decide⟩,5,none,some (initial.regs.rsp-96#64,8)⟩ := by
    change (⟨(refreshArg4 initial found).rip,5,none,some ((refreshFitsCall initial found).regs.rsp,8)⟩ : Access) = _
    rw [setup.2.pc, (refresh_fits_registers entry run equalDone done).2.2.2.2.1]
  rw [access] at call
  exact setup.1.append call

theorem public_refresh_fits_phase {ga gb : Grants} {a b ua ub ta tb fa fb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (selectedA : findIndex a left = some i) (selectedB : findIndex b right = some i)
    (presentA : fa.regs.rax ≠ 0#64) (presentB : fb.regs.rax ≠ 0#64)
    (newerA : ¬ (knownLoaded a fa).regs.rcx.toNat ≤
      ((knownLoaded a fa).mem.readSize .q ((knownLoaded a fa).regs.r12 + 112#64)).toNat)
    (newerB : ¬ (knownLoaded b fb).regs.rcx.toNat ≤
      ((knownLoaded b fb).mem.readSize .q ((knownLoaded b fb).regs.r12 + 112#64)).toNat)
    (acceptedA : (Discv5.ENREndpoint.reference (inputFields a)).1 ≠ 0#64)
    (acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64) :
    ∃ ra' rb' ea eb events,
      Discv5.IPFits.X86_64.Completed (refreshFitsCall a fa) ra' ea ∧
      Discv5.IPFits.X86_64.Completed (refreshFitsCall b fb) rb' eb ∧
      Replay a.rip (continuation a) fa events ra' ∧ Replay b.rip (continuation b) fb events rb' ∧
      ra'.regs.rax = rb'.regs.rax := by
  obtain ⟨ra', ca, _, completedA, _⟩ := native_refresh_fits_completed entryA runA equalA findA acceptedA
  obtain ⟨rb', cb, _, completedB, _⟩ := native_refresh_fits_completed entryB runB equalB findB acceptedB
  have actualA := refresh_fits_completed_granted entryA runA equalA findA acceptedA completedA
  have actualB := refresh_fits_completed_granted entryB runB equalB findB acceptedB completedB
  have pub := public_refresh_fits_child entryA entryB same runA runB equalA equalB findA findB selectedA selectedB
  have shared := X86_64.discv5_ip_fits.equal.disclosure (fitsAuthority ga) (fitsAuthority gb)
    _ _ _ _ _ _ (refresh_fits_entry entryA runA equalA findA acceptedA)
    (refresh_fits_entry entryB runB equalB findB acceptedB) pub completedA completedB
  have fullA := (refresh_fits_prelude entryA runA equalA findA presentA selectedA newerA).append actualA.1
  have fullB := (refresh_fits_prelude entryB runB equalB findB presentB selectedB newerB).append actualB.1
  have prelude : refreshPrelude a i = refreshPrelude b i := by
    simp only [refreshPrelude, refreshPrepareEvents, public_known_compare_events same, same.pc, same.sp,
      public_slot_address same]
  refine ⟨ra', rb', ca, cb, _, completedA, completedB, fullA, ?_, shared.2.1⟩
  rw [prelude, shared.1]
  exact fullB

theorem refresh_result_test_exact {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs) :
    Replay initial.rip (continuation initial) last
      [event initial.rip ⟨38, by decide⟩, event initial.rip ⟨39, by decide⟩, event initial.rip ⟨40, by decide⟩]
      (refreshResultTest initial last) ∧
      Cursor initial ⟨41, by decide⟩ (refreshResultTest initial last) ∧
      (refreshResultTest initial last).flags.zf = (last.regs.rax == 0#64) := by
  have start := refresh_return_cursor entry run equalDone done accepted fitsDone
  obtain ⟨a, ac⟩ := start.moveAt (j := ⟨39, by decide⟩) entry .rcx .rax 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨39, by decide⟩ (refreshResultMove initial last) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨40, by decide⟩) entry .rax .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨40, by decide⟩ (refreshResultSlot initial last) at bc
  obtain ⟨c, cc, flag⟩ := bc.testRegisterAt (j := ⟨41, by decide⟩) entry .rcx (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨41, by decide⟩ (refreshResultTest initial last) at cc
  refine ⟨(a.append b).append c, cc, ?_⟩
  simpa [refreshResultSlot, refreshResultMove, movePC, Regs.get, Regs.set] using flag

def refreshDecisionEvents (s : Cpu) : List Access :=
  [event s.rip ⟨38, by decide⟩, event s.rip ⟨39, by decide⟩, event s.rip ⟨40, by decide⟩,
   event s.rip ⟨41, by decide⟩]

theorem refresh_result_decision_exact {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs) :
    let site : Site := if last.regs.rax = 0#64 then ⟨109, by decide⟩ else ⟨42, by decide⟩
    let next := (refreshResultTest initial last).setRip (sitePC initial.rip site)
    Replay initial.rip (continuation initial) last (refreshDecisionEvents initial) next ∧ Cursor initial site next := by
  obtain ⟨before, cursor, flag⟩ := refresh_result_test_exact entry run equalDone done accepted fitsDone
  dsimp only
  by_cases zero : last.regs.rax = 0#64
  · simp only [zero, if_pos]
    have test : Cc.e.eval (refreshResultTest initial last).flags = true := by
      change (refreshResultTest initial last).flags.zf = true
      rw [flag]; simp [zero]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨109, by decide⟩) entry .e 287 true 6
      (by decide +kernel) test (by decide +kernel)
    exact ⟨before.append path, finish⟩
  · simp only [zero, if_false]
    have test : Cc.e.eval (refreshResultTest initial last).flags = false := by
      change (refreshResultTest initial last).flags.zf = false
      rw [flag]; simp [zero]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨42, by decide⟩) entry .e 287 false 6
      (by decide +kernel) test (by decide +kernel)
    exact ⟨before.append path, finish⟩

theorem refresh_denied_exact {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (denied : last.regs.rax = 0#64) :
    ∃ finished, Replay initial.rip (continuation initial) last
      (refreshDecisionEvents initial ++ event initial.rip ⟨109, by decide⟩ :: returnEvents initial) finished ∧
      finished.rip = continuation initial := by
  have branch := refresh_result_decision_exact entry run equalDone done accepted fitsDone
  dsimp only at branch
  simp only [denied, if_pos] at branch
  obtain ⟨path, cursor⟩ := branch
  let s := (refreshResultTest initial last).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
    intro p hp
    exact refresh_ready_above entry run equalDone done accepted fitsDone hp
  have saved := saved_from_above entry run prior
  have frame := refresh_return_frame entry run equalDone done accepted fitsDone
  have sp : s.regs.rsp = initial.regs.rsp - 88#64 := frame.2.2.1
  obtain ⟨finished, tail, rip⟩ := finish_exact entry cursor sp saved.1 saved.2
  exact ⟨finished, path.append tail, rip⟩


end Discv5.NodeAdd.X86_64
