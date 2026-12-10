import Proofs.Discv5ShellCloseLinuxRISCV64Tracked

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Machine granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (GPR Registers agrees setReg pc sp link putNext_agrees putPC_agrees
  agrees_write run_add run_binaryAdd run_branch userEnvCall prepare_clock_trap)
open Discv5.ENREndpoint.RISCV64 (writeRAM writeRAM_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

theorem straight_to (base : Address) (i j : Slot)
    (edge : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    straight base i = sitePC base j := by
  unfold straight sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, edge]

private theorem reg_preserved (s : Machine) (dst : GPR) (value : Address)
    (scratch : dst = .a0 ∨ dst = .a7 ∨ dst = .t0 ∨ dst = .t1) : Kept s (dst.write s value) := by
  rcases scratch with rfl | rfl | rfl | rfl <;> exact put_keeps _ _ _ rfl

theorem step_register {place : Placement} {c : Completion} {initial s : Machine}
    {owned : Option Socket} {table : DescriptorTable} (entry : Entry place owned table initial)
    (i j : Slot) (rf : Registers) (atSite : Cursor place initial i rf s)
    (ordinary : i ≠ 6) (edge : straight (pc initial) i = sitePC (pc initial) j)
    (dst : GPR) (value : Address) (scratch : dst = .a0 ∨ dst = .a7 ∨ dst = .t0 ∨ dst = .t1)
    (effect : ∀ current, Stable place (pc initial) initial current → agrees current rf →
      found place current (input initial) = found place s (input initial) →
      (executeScalar (siteAt i).scalar).run (put current .nextPC (straight (pc initial) i)) =
        .ok (.Retire_Success ()) (dst.write (put current .nextPC (straight (pc initial) i)) value)) :
    let t := put (dst.write (put s .nextPC (straight (pc initial) i)) value) .PC (sitePC (pc initial) j)
    Cursor place initial j (setReg rf dst value) t ∧ t.mem = s.mem ∧
    Tracked place initial c s [observe (pc initial) i s] t := by
  intro t
  let stage := put s .nextPC (straight (pc initial) i)
  let written := dst.write stage value
  have known := agrees_write (putNext_agrees atSite.known (straight (pc initial) i)) dst value
  have stable : Stable place (pc initial) initial t :=
    ((atSite.stable.trans (put_stable s _ _ rfl)).trans
      (stable_same (reg_preserved stage dst value scratch) (dst.mem_write stage value))).trans
      (put_stable written _ _ rfl)
  have nextPC : written.regs.get? .nextPC = some (sitePC (pc initial) j) :=
    (dst.next_write stage value).trans ((read_put s _ _).trans (congrArg some edge))
  refine ⟨⟨stable, putPC_agrees known _, read_put _ _ _⟩, dst.mem_write stage value,
    tracked_next entry i rf atSite ordinary _ (effect s atSite.stable atSite.known rfl) nextPC ?_⟩
  intro a byte peer
  have live := patch_cursor atSite byte peer
  have word := word_patch (s := s) (byte := byte) peer (origin := input initial)
    (fun j fits => offset_in_region entry.contextValid (by change j < 64; omega))
  have altered := effect _ live.stable live.known word
  cases dst <;> exact altered

def quiet (base : Address) (i : Slot) : Observation :=
  ⟨sitePC base i, granulesAt (sitePC base i) (siteAt i).encoding, none, none, none⟩

def readSocket (base origin : Address) : Observation := {quiet base 0 with read := some (origin, 8)}
def writeSocket (base origin : Address) : Observation := {quiet base 3 with write := some (origin, 8)}
def closeSocket (base fd : Address) : Observation := {quiet base 6 with call := some ⟨57, fd⟩}

def trace (place : Placement) (s : Machine) : List Observation :=
  let base := pc s
  let fd := found place s (input s)
  [readSocket base (input s), quiet base 1, quiet base 2] ++
  (if fd = closed then [] else [writeSocket base (input s), quiet base 4, quiet base 5, closeSocket base fd]) ++
  [quiet base 7, quiet base 8]

def MemoryResult (place : Placement) (s t : Machine) : Prop :=
  t.mem = (if found place s (input s) = closed then s
    else writeRAM s (place.backing (input s)) 8 closed).mem

private theorem initial_agrees {s : Machine} {rf : Registers} (known : agrees s rf) :
    rf .zero = 0#64 ∧ rf .ra = link s ∧ rf .a0 = input s := by
  have zero := Option.some.inj (known .zero)
  exact ⟨zero.symm, (congrArg (fun o => o.getD 0) (known .ra)).symm,
    (congrArg (fun o => o.getD 0) (known .a0)).symm⟩

private theorem load_initial {place : Placement} {owned : Option Socket} {table : DescriptorTable}
    {s : Machine} (c : Completion) (entry : Entry place owned table s) (rf : Registers) (known : agrees s rf) :
    ∃ mid,
      Cursor place s 2 (setReg (setReg rf .t0 (found place s (input s))) .t1 closed) mid ∧ mid.mem = s.mem ∧
      Tracked place s c s [readSocket (pc s) (input s), quiet (pc s) 1] mid := by
  have atStart : sitePC (pc s) 0 = pc s := BitVec.add_zero _
  let initial : Cursor place s 0 rf s := ⟨Stable.refl _ _ _, known, atStart.symm ▸ entry.initialPC⟩
  have load := step_register (c := c) entry 0 1 rf initial (by decide) (straight_to _ _ _ rfl)
    .t0 (found place s (input s)) (by simp) (by
      intro current stable agreesCurrent word
      have atInput : GPR.a0.read (put current .nextPC (straight (pc s) 0)) = some (input s) := by
        rw [← (initial_agrees known).2.2]
        exact putNext_agrees agreesCurrent _ .a0
      have result := run_load entry.ram (stable.trans (put_stable current .nextPC _ rfl)) atInput entry.aligned
      exact word ▸ result)
  obtain ⟨next, unchanged, reading⟩ := load
  have zero : setReg rf .t0 (found place s (input s)) .zero = 0#64 := by
    simpa [setReg] using (initial_agrees known).1
  have sentinel := step_register (c := c) entry 1 2 _ next (by decide) (straight_to _ _ _ rfl)
    .t1 closed (by simp) (by
      intro _ _ known _
      have step := run_add _ _ (putNext_agrees known (straight (pc s) 1)) .t1 .zero (-1#12)
      rw [zero, BitVec.zero_add] at step
      exact step)
  obtain ⟨cursor, same, writing⟩ := sentinel
  exact ⟨_, cursor, same.trans unchanged, reading.append writing⟩

private theorem run_open_branch {place : Placement} {owned : Option Socket} {table : DescriptorTable}
    {s current : Machine} (c : Completion) (entry : Entry place owned table s)
    (rf : Registers) (atSite : Cursor place s 3 rf current)
    (descriptor : rf .t0 = found place s (input s)) (saved : rf .a0 = input s)
    (sentinel : rf .t1 = closed) (zero : rf .zero = 0#64) (savedLink : rf .ra = link s)
    (memory : current.mem = s.mem) :
    ∃ mid middleRegs,
      Cursor place s 7 middleRegs mid ∧ middleRegs .zero = 0#64 ∧ middleRegs .ra = link s ∧
      mid.mem = (writeRAM s (place.backing (input s)) 8 closed).mem ∧
      Tracked place s c current
        [writeSocket (pc s) (input s), quiet (pc s) 4, quiet (pc s) 5,
         closeSocket (pc s) (found place s (input s))] mid := by
  let ready := put current .nextPC (straight (pc s) 3)
  let written := writeRAM ready (place.backing (input s)) 8 closed
  let stored := put written .PC (sitePC (pc s) 4)
  have stage : Stable place (pc s) s ready := atSite.stable.trans (put_stable current .nextPC _ rfl)
  have known := putNext_agrees atSite.known (straight (pc s) 3)
  have dest : GPR.a0.read ready = some (input s) := by simpa only [saved] using known .a0
  have data : GPR.t1.read ready = some closed := by simpa only [sentinel] using known .t1
  have effect := run_store entry.ram stage dest data entry.aligned
  have eqPC : written.regs.get? .nextPC = some (sitePC (pc s) 4) :=
    (read_put current .nextPC _).trans (congrArg some (straight_to _ _ _ rfl))
  have store := tracked_next (c := c) entry 3 rf atSite (by decide) (sitePC (pc s) 4) effect eqPC (by
    intro a byte peer
    have effect := run_store entry.ram (stage.trans (patch_preserves byte peer)) dest data entry.aligned
    rw [patch_ram_word entry byte peer closed] at effect
    exact effect)
  have byteScope (i : Nat) (fit : i < 8) : (context (input s)).Contains (input s + BitVec.ofNat 64 i) :=
    offset_in_region entry.contextValid (show i < 64 by omega)
  have stableWritten : Stable place (pc s) ready written := by
    refine ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro a never
      apply writeRAM_outside
      intro i fit eq
      apply never
      rw [eq, ← entry.ram.contiguous i fit]
      exact entry.ram.ordinaryContext _ (byteScope i fit)
    · intro a codeByte
      apply writeRAM_outside
      intro i fit eq
      exact entry.ram.separate _ _ (byteScope i fit) codeByte ((entry.ram.contiguous i fit).trans eq.symm)
  have cursor : Cursor place s 4 rf stored := ⟨
    (stage.trans stableWritten).trans (put_stable written .PC _ rfl),
    putPC_agrees known _, read_put _ _ _⟩
  have moved := step_register (c := c) entry 4 5 rf cursor (by decide) (straight_to _ _ _ rfl)
    .a0 (found place s (input s)) (by simp) (by
      intro _ _ known _
      have step := run_binaryAdd _ _ (putNext_agrees known (straight (pc s) 4)) .a0 .zero .t0
      rw [zero, BitVec.zero_add, descriptor] at step
      exact step)
  obtain ⟨atNumber, movedMem, movedRun⟩ := moved
  have numbered := step_register (c := c) entry 5 6 _ atNumber (by decide) (straight_to _ _ _ rfl)
    .a7 57 (by simp) (by
      intro _ _ known _
      have step := run_add _ _ (putNext_agrees known (straight (pc s) 5)) .a7 .zero 57
      rw [show setReg rf .a0 (found place s (input s)) .zero = 0#64 from zero, BitVec.zero_add] at step
      exact step)
  obtain ⟨atTrap, numberedMem, numberedRun⟩ := numbered
  let movedState := put (GPR.a0.write (put stored .nextPC (straight (pc s) 4)) (found place s (input s)))
    .PC (sitePC (pc s) 5)
  let readyState := put (GPR.a7.write (put movedState .nextPC (straight (pc s) 5)) 57)
    .PC (sitePC (pc s) 6)
  let trappedState := put readyState .nextPC (straight (pc s) 6)
  have native := live_fetch entry.ram atTrap.stable entry.loaded entry.codeValid entry.codeAligned 6 atTrap.atPC
  have trapped := prepare_clock_trap _ (sitePC (pc s) 6)
    ((atTrap.stable.1.registers .cur_privilege rfl).trans entry.ram.user) atTrap.atPC
  have trapEffect :
      (prepare 4 (.ECALL ())).run readyState = .ok (userEnvCall (sitePC (pc s) 6)) trappedState := trapped
  let completed := completeClose (sitePC (pc s) 7) c trappedState
  have number : readyState.regs.get? .x17 = some 57#64 := atTrap.known .a7
  have done : Tracked place s c readyState [observe (pc s) 6 readyState] completed := by
    refine .next (.close atTrap.atPC (atTrap.inside entry) native.1 native.2 trapEffect number (.done _))
      ?_ (.done _)
    intro a byte peer
    have altered := patch_cursor atTrap byte peer
    have native := live_fetch entry.ram altered.stable entry.loaded entry.codeValid entry.codeAligned 6 altered.atPC
    have trapped := prepare_clock_trap (patch readyState a byte) (sitePC (pc s) 6)
      ((altered.stable.1.registers .cur_privilege rfl).trans entry.ram.user) altered.atPC
    exact .close altered.atPC (altered.inside entry) native.1 native.2 trapped number (.done _)
  have recv := agrees_write (putNext_agrees atTrap.known (straight (pc s) 6)) .a0 c.status
  have completedKnown := putPC_agrees (putNext_agrees recv (sitePC (pc s) 7)) (sitePC (pc s) 7)
  have completedStable : Stable place (pc s) s completed :=
    (((atTrap.stable.trans (put_stable readyState .nextPC (straight (pc s) 6) rfl)).trans
      (put_stable trappedState .x10 c.status rfl)).trans
      (put_stable _ .nextPC (sitePC (pc s) 7) rfl)).trans (put_stable _ .PC (sitePC (pc s) 7) rfl)
  have memoryResult : completed.mem = (writeRAM s (place.backing (input s)) 8 closed).mem := by
    change _ = _
    rw [show completed.mem = stored.mem from numberedMem.trans movedMem]
    show (writeRAM ready (place.backing (input s)) 8 closed).mem = _
    unfold writeRAM
    rw [show ready.mem = s.mem from memory]
  have before : input current = input s := by simpa [input, GPR.read, saved] using congrArg (fun x => Option.getD x 0) (atSite.known .a0)
  have argument : input readyState = found place s (input s) := by
    have h := atTrap.known .a0
    simpa [input, GPR.read, setReg] using congrArg (fun x => Option.getD x 0) h
  have readEvent : observe (pc s) 3 current = writeSocket (pc s) (input s) := by
    simp [observe, before, writeSocket, quiet]
  have trapEvent : observe (pc s) 6 readyState = closeSocket (pc s) (found place s (input s)) := by
    simp [observe, closeSocket, quiet, number, argument]
  rw [readEvent] at store
  rw [trapEvent] at done
  exact ⟨completed, _, ⟨completedStable, completedKnown, read_put _ _ _⟩, zero, savedLink, memoryResult,
    store.append (movedRun.append (numberedRun.append done))⟩

private theorem branch_on_socket {place : Placement} {owned : Option Socket} {table : DescriptorTable}
    {s current : Machine} {c : Completion} (entry : Entry place owned table s)
    (rf : Registers) (atSite : Cursor place s 2 rf current)
    (descriptor : rf .t0 = found place s (input s)) (sentinel : rf .t1 = closed) :
    let target : Slot := if found place s (input s) = closed then 7 else 3
    ∃ mid, Cursor place s target rf mid ∧ mid.mem = current.mem ∧
      Tracked place s c current [quiet (pc s) 2] mid := by
  intro target
  let ready := put current .nextPC (straight (pc s) 2)
  have stable := atSite.stable.trans (put_stable current .nextPC (straight (pc s) 2) rfl)
  have known := putNext_agrees atSite.known (straight (pc s) 2)
  have next := read_put current .nextPC (straight (pc s) 2)
  have here : ready.regs.get? .PC = some (sitePC (pc s) 2) :=
    (read_put_other _ _ _ _ (by decide)).trans atSite.atPC
  have targetPC : sitePC (pc s) 2 + 18#64 = sitePC (pc s) 7 := BitVec.add_assoc _ _ _
  have aligned : ((rf .t0 == rf .t1) == true) = true →
      Sail.BitVec.access (sitePC (pc s) 2 + (18#13).signExtend 64) 0 = 0#1 := by
    intro _
    change Sail.BitVec.access (sitePC (pc s) 2 + 18#64) 0 = 0#1
    rw [targetPC]
    exact site_halfword (by have := entry.codeAligned; omega) 7
  have effect (u : Machine) (atState : Stable place (pc s) s u)
      (registers : agrees u rf) (atPC : u.regs.get? .PC = some (sitePC (pc s) 2)) :=
    run_branch u rf registers .t0 .t1 true 18 (sitePC (pc s) 2) atPC aligned
      (entry.ram.profile u atState).1
  by_cases test : found place s (input s) = closed
  · have selection : ((rf .t0 == rf .t1) == true) = true := by simp [descriptor, sentinel, test]
    have ordinary := effect ready stable known here
    rw [if_pos selection] at ordinary
    have edge := tracked_next (c := c) entry 2 rf atSite (by decide) (sitePC (pc s) 7) ordinary
      ((read_put ready .nextPC _).trans (congrArg some targetPC)) (by
        intro a byte peer
        have alternative := effect (patch ready a byte) (stable.trans (patch_preserves byte peer)) known here
        rw [if_pos selection] at alternative
        exact alternative)
    let written := put ready .nextPC (sitePC (pc s) 2 + (18#13).signExtend 64)
    let mid := put written .PC (sitePC (pc s) 7)
    have stableJump : Stable place (pc s) s written := stable.trans (put_stable ready .nextPC _ rfl)
    have cursor : Cursor place s 7 rf mid := ⟨stableJump.trans (put_stable written .PC _ rfl),
      putPC_agrees (putNext_agrees known _) _, read_put _ _ _⟩
    change ∃ mid, Cursor place s (if found place s (input s) = closed then 7 else 3) rf mid ∧ _
    rw [if_pos test]
    exact ⟨mid, cursor, rfl, edge⟩
  · have selection : ¬ ((rf .t0 == rf .t1) == true) = true := by simp [descriptor, sentinel, test]
    have ordinary := effect ready stable known here
    rw [if_neg selection] at ordinary
    have edge := tracked_next (c := c) entry 2 rf atSite (by decide) (sitePC (pc s) 3) ordinary
      (next.trans (congrArg some (straight_to _ _ _ rfl))) (by
        intro a byte peer
        have alternative := effect (patch ready a byte) (stable.trans (patch_preserves byte peer)) known here
        rw [if_neg selection] at alternative
        exact alternative)
    let mid := put ready .PC (sitePC (pc s) 3)
    have cursor : Cursor place s 3 rf mid :=
      ⟨stable.trans (put_stable ready .PC _ rfl), putPC_agrees known _, read_put _ _ _⟩
    change ∃ mid, Cursor place s (if found place s (input s) = closed then 7 else 3) rf mid ∧ _
    rw [if_neg test]
    exact ⟨mid, cursor, rfl, edge⟩

private theorem finish_close {place : Placement} {owned : Option Socket} {table : DescriptorTable}
    {s current : Machine} {c : Completion} (entry : Entry place owned table s)
    (rf : Registers) (atSite : Cursor place s 7 rf current)
    (zero : rf .zero = 0#64) (savedLink : rf .ra = link s) :
    ∃ t, t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = some 0#64 ∧
      Stable place (pc s) s t ∧ t.mem = current.mem ∧
      Tracked place s c current [quiet (pc s) 7, quiet (pc s) 8] t := by
  have result := step_register (c := c) entry 7 8 rf atSite (by decide) (straight_to _ _ _ rfl)
    .a0 0 (by simp) (by
      intro _ _ known _
      have step := run_add _ _ (putNext_agrees known (straight (pc s) 7)) .a0 .zero 0
      rw [zero, BitVec.zero_add] at step
      exact step)
  obtain ⟨atReturn, memory, resultRun⟩ := result
  let zeroed := put (GPR.a0.write (put current .nextPC (straight (pc s) 7)) 0)
    .PC (sitePC (pc s) 8)
  let ready := put zeroed .nextPC (straight (pc s) 8)
  have stable := atReturn.stable.trans (put_stable zeroed .nextPC (straight (pc s) 8) rfl)
  have known := putNext_agrees atReturn.known (straight (pc s) 8)
  have returnAddress : ready.regs.get? .x1 = some (link s) := by
    simpa [GPR.read, setReg, savedLink] using known .ra
  have profile := entry.ram.profile ready stable
  have effect := run_link_return ready (link s) (straight (pc s) 8) returnAddress
    (read_put zeroed .nextPC _) entry.returnAligned profile.1 profile.2
  let jumped := put ready .nextPC (link s)
  let t := put jumped .PC (link s)
  have replay := tracked_next (c := c) entry 8 _ atReturn (by decide) (link s) effect
    (read_put ready .nextPC _) (by
      intro a byte peer
      have altered := stable.trans (patch_preserves byte peer)
      have profile := entry.ram.profile (patch ready a byte) altered
      exact run_link_return (patch ready a byte) (link s) (straight (pc s) 8) returnAddress
        (read_put zeroed .nextPC _) entry.returnAligned profile.1 profile.2)
  have status : t.regs.get? .x10 = some 0#64 := by
    have value := putPC_agrees (putNext_agrees known (link s)) (link s) .a0
    simpa [setReg, GPR.read] using value
  exact ⟨t, read_put _ _ _, status, (stable.trans (put_stable ready .nextPC _ rfl)).trans
    (put_stable jumped .PC _ rfl), memory, resultRun.append replay⟩

theorem execute {place : Placement} {owned : Option Socket} {table : DescriptorTable}
    {s : Machine} (c : Completion) (entry : Entry place owned table s) :
    ∃ t, Tracked place s c s (trace place s) t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some 0#64 ∧
      Stable place (pc s) s t ∧ MemoryResult place s t := by
  obtain ⟨rf, known⟩ := entry.registers
  obtain ⟨zero, savedLink, saved⟩ := initial_agrees known
  obtain ⟨mid, atBranch, same, head⟩ := load_initial c entry rf known
  let regs := setReg (setReg rf .t0 (found place s (input s))) .t1 closed
  have descriptor : regs .t0 = found place s (input s) := by simp [regs, setReg]
  have sentinel : regs .t1 = closed := by simp [regs, setReg]
  have zero' : regs .zero = 0#64 := by simpa [regs, setReg] using zero
  have savedLink' : regs .ra = link s := by simpa [regs, setReg] using savedLink
  have saved' : regs .a0 = input s := by simpa [regs, setReg] using saved
  have branch := branch_on_socket (c := c) entry regs atBranch descriptor sentinel
  by_cases test : found place s (input s) = closed
  · simp only [if_pos test] at branch
    obtain ⟨arrived, atFinish, mem, jumped⟩ := branch
    obtain ⟨t, returned, status, stable, finalMem, finish⟩ := finish_close (c := c) entry regs atFinish zero' savedLink'
    refine ⟨t, ?_, returned, status, stable, ?_⟩
    · simpa only [trace, if_pos test, List.cons_append, List.nil_append] using head.append (jumped.append finish)
    · simpa [MemoryResult, test] using finalMem.trans (mem.trans same)
  · simp only [if_neg test] at branch
    obtain ⟨arrived, atOpen, mem, jumped⟩ := branch
    obtain ⟨finishEntry, finishRegs, atFinish, zero'', savedLink'', updated, work⟩ :=
      run_open_branch c entry regs atOpen descriptor saved' sentinel zero' savedLink' (mem.trans same)
    obtain ⟨t, returned, status, stable, finalMem, finish⟩ :=
      finish_close (c := c) entry finishRegs atFinish zero'' savedLink''
    refine ⟨t, ?_, returned, status, stable, ?_⟩
    · simpa only [trace, if_neg test, List.cons_append, List.nil_append] using head.append (jumped.append (work.append finish))
    · simpa [MemoryResult, test] using finalMem.trans updated

end Discv5.ShellClose.LinuxRISCV64
