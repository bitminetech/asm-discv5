import Proofs.Discv5NodeAddX86_64Saved

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (pop_effect return_effect)

def popSite (n : Nat) : Site := ⟨110 + n % 7, by omega⟩
def popEvent (s : Cpu) (n : Nat) : Access :=
  ⟨sitePC s.rip (popSite n), if n < 4 then 2 else 1, some (spillAddress s (6 - n), 8), none⟩
def popTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => popTrace s n ++ [popEvent s n]
def restoreRegs (s : Cpu) (r : Regs) (n : Nat) : Regs :=
  {r with
    r15 := if 1 ≤ n then s.regs.r15 else r.r15
    r14 := if 2 ≤ n then s.regs.r14 else r.r14
    r13 := if 3 ≤ n then s.regs.r13 else r.r13
    r12 := if 4 ≤ n then s.regs.r12 else r.r12
    rbp := if 5 ≤ n then s.regs.rbp else r.rbp
    rbx := if 6 ≤ n then s.regs.rbx else r.rbx}
def afterPop (initial adjusted : Cpu) (n : Nat) : Cpu :=
  let regs := restoreRegs initial adjusted.regs n
  {adjusted with
    regs := {regs with rsp := spillAddress initial (6 - n)}
    rip := sitePC initial.rip (popSite n)}

private theorem pop_inst (n : Nat) (fit : n < 6) :
    instructionAt (popSite n) = ⟨.pop .q (.reg (spillRegister (5 - n))), if n < 4 then 2 else 1⟩ ∧
    BitVec.ofNat 64 offsets[(popSite n).val]! + BitVec.ofNat 64 (if n < 4 then 2 else 1) =
      BitVec.ofNat 64 offsets[(popSite (n + 1)).val]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pop_step {g : Grants} {initial s : Cpu} (entry : Entry g initial enr)
    (live : s.ms = none) (image : ImageLoaded initial.rip s.mem)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (n : Nat) (fit : n < 6) :
    Replay initial.rip (continuation initial) (afterPop initial s n) [popEvent initial n]
      (afterPop initial s (n + 1)) := by
  let u := afterPop initial s n
  obtain ⟨instruction, next⟩ := pop_inst n fit
  have nextSP : u.regs.rsp + 8#64 = spillAddress initial (6 - (n + 1)) := by
    change spillAddress initial (6 - n) + 8#64 = _
    rw [← show 6 - (n + 1) + 1 = 6 - n by omega, ← spill_one_less, BitVec.sub_add_cancel]
  have readValue : u.mem.readSize .q u.regs.rsp = initial.regs.get (spillRegister (5 - n)) := by
    change s.mem.readSize .q (spillAddress initial (6 - n)) = _
    rw [← show 5 - n + 1 = 6 - n by omega]
    exact saved _ (by omega)
  have executed : step (instructionAt (popSite n)) u = afterPop initial s (n + 1) := by
    rw [instruction, pop_effect u _ _ live, readValue, nextSP]
    have nextPC := site_add initial.rip (popSite n) (popSite (n + 1))
      (BitVec.ofNat 64 (if n < 4 then 2 else 1)) next
    change (Cpu.setReg (Cpu.setReg u .q .rsp _) .q _ _).setRip
      (sitePC initial.rip (popSite n) + _) = _
    rw [nextPC]
    have splitN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases splitN with h | h | h | h | h | h <;>
      simp [u, afterPop, h, restoreRegs, spillRegister, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView_q]
  have cursor : Cursor initial (popSite n) u := ⟨rfl, live, image⟩
  apply cursor.instruction entry executed
  simp only [instruction, observe, popEvent]
  rfl

theorem pops {g : Grants} {initial s : Cpu} (entry : Entry g initial enr)
    (live : s.ms = none) (image : ImageLoaded initial.rip s.mem)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (n : Nat) (fit : n ≤ 6) :
    Replay initial.rip (continuation initial) (afterPop initial s 0)
      (popTrace initial n) (afterPop initial s n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (pop_step entry live image saved n (by omega))

def finishState (initial adjusted : Cpu) : Cpu :=
  ((afterPop initial adjusted 6).setReg .q .rsp (initial.regs.rsp + 8#64)).setRip (continuation initial)

theorem finish {g : Grants} {initial s : Cpu} (entry : Entry g initial enr)
    (live : s.ms = none) (image : ImageLoaded initial.rip s.mem)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (link : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    Replay initial.rip (continuation initial) (afterPop initial s 0)
      (popTrace initial 6 ++ [⟨sitePC initial.rip ⟨116, by decide⟩, 1,
        some (initial.regs.rsp, 8), none⟩]) (finishState initial s) := by
  let v := afterPop initial s 6
  have spV : v.regs.rsp = initial.regs.rsp := by
    change spillAddress initial 0 = _
    simp [spillAddress]
  have childLink : Discv5.Bucket.X86_64.continuation v = continuation initial := by
    change v.mem.readSize .q v.regs.rsp = _
    rw [spV]
    exact link
  have executed : step (instructionAt ⟨116, by decide⟩) v = finishState initial s := by
    change step ⟨.ret, 1⟩ v = _
    rw [return_effect v live (by rw [childLink]; exact entry.returnCanonical), childLink, spV]
    rfl
  have cursor : Cursor initial ⟨116, by decide⟩ v := ⟨rfl, live, image⟩
  have obs : observe v (instructionAt ⟨116, by decide⟩) =
      ⟨sitePC initial.rip ⟨116, by decide⟩, 1, some (initial.regs.rsp, 8), none⟩ := by
    change (⟨v.rip, 1, some (v.regs.rsp, 8), none⟩ : Access) = _
    rw [cursor.pc, spV]
  exact (pops entry live image saved 6 (by omega)).append (cursor.instruction entry executed obs)

theorem finish_registers (initial adjusted : Cpu) :
    (finishState initial adjusted).regs.rsp = initial.regs.rsp + 8#64 ∧
    (finishState initial adjusted).regs.rbx = initial.regs.rbx ∧
    (finishState initial adjusted).regs.rbp = initial.regs.rbp ∧
    (finishState initial adjusted).regs.r12 = initial.regs.r12 ∧
    (finishState initial adjusted).regs.r13 = initial.regs.r13 ∧
    (finishState initial adjusted).regs.r14 = initial.regs.r14 ∧
    (finishState initial adjusted).regs.r15 = initial.regs.r15 ∧
    (finishState initial adjusted).regs.rax = adjusted.regs.rax := by
  simp [finishState, afterPop, restoreRegs, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView_q]

def rejectedState (initial child : Cpu) : Cpu :=
  (testRax child (sitePC initial.rip ⟨14, by decide⟩)).setRip (sitePC initial.rip ⟨109, by decide⟩)
def releasedState (initial child : Cpu) : Cpu :=
  releaseFrame (rejectedState initial child) (sitePC initial.rip ⟨110, by decide⟩)

theorem endpoint_rejection_finish {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (reject : child.regs.rax = 0#64) :
    ∃ events, Replay initial.rip (continuation initial) child events (finishState initial (releasedState initial child)) ∧
      (finishState initial (releasedState initial child)).regs.rax = 0#64 ∧
      (finishState initial (releasedState initial child)).regs.rsp = initial.regs.rsp + 8#64 ∧
      (finishState initial (releasedState initial child)).regs.rbx = initial.regs.rbx ∧
      (finishState initial (releasedState initial child)).regs.rbp = initial.regs.rbp ∧
      (finishState initial (releasedState initial child)).regs.r12 = initial.regs.r12 ∧
      (finishState initial (releasedState initial child)).regs.r13 = initial.regs.r13 ∧
      (finishState initial (releasedState initial child)).regs.r14 = initial.regs.r14 ∧
      (finishState initial (releasedState initial child)).regs.r15 = initial.regs.r15 ∧ events.length = 10 := by
  have tested := endpoint_result_test entry run
  have branch := endpoint_decision entry run
  simp only [reject, if_pos] at branch
  have released := release_frame entry branch.2
  have sp : (releasedState initial child).regs.rsp = spillAddress initial 6 := by
    change child.regs.rsp + 40#64 = _
    rw [returned_stack initial child run]
    change (initial.regs.rsp - 88#64) + 40#64 = initial.regs.rsp - 48#64
    have eq : 88#64 = 48#64 + 40#64 := by decide
    rw [eq, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have zero : afterPop initial (releasedState initial child) 0 = releasedState initial child := by
    change {releasedState initial child with regs := {(releasedState initial child).regs with rsp := spillAddress initial 6}} = _
    rw [← sp]
  have live : (releasedState initial child).ms = none := released.2.live
  have image : ImageLoaded initial.rip (releasedState initial child).mem := released.2.image
  have saved (i : Nat) (hi : i < 6) : (releasedState initial child).mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i) :=
    returned_saved_word entry run hi
  have link : (releasedState initial child).mem.readSize .q initial.regs.rsp = continuation initial := by
    change child.mem.readSize .q initial.regs.rsp = continuation initial
    exact returned_return_slot entry run
  have final := finish entry live image saved link
  rw [zero] at final
  have regs := finish_registers initial (releasedState initial child)
  refine ⟨_, ((tested.1.append branch.1).append released.1).append final, ?_, regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1, regs.2.2.2.2.2.1, regs.2.2.2.2.2.2.1, by simp [popTrace]⟩
  exact regs.2.2.2.2.2.2.2.trans reject

theorem rejected_execution {g : Grants} {s : Cpu} (entry : Entry g s enr)
    (reject : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).1 = 0#64) :
    ∃ t events, Replay s.rip (continuation s) s events t ∧
      t.rip = continuation s ∧ t.regs.rax = 0#64 ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
      (∀ p, ¬(stack s).Contains p → t.mem.read p = s.mem.read p) ∧ events.length ≤ 55 := by
  obtain ⟨child, run, childPath⟩ := endpoint_completed entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry, reject] at status
  obtain ⟨last, tail, zero, rsp, rbx, rbp, r12, r13, r14, r15, tailLength⟩ := endpoint_rejection_finish entry run status
  have before := ((native_frame entry).append (native_setup entry).1).append (native_endpoint_call entry)
  have full := (before.append childPath).append tail
  refine ⟨_, _, full, rfl, zero, rsp, rbx, rbp, r12, r13, r14, r15, ?_, ?_⟩
  · intro p outside
    change child.mem.read p = s.mem.read p
    exact endpoint_result_outside entry run outside
  · have bound := Discv5.ENREndpoint.X86_64.expected_bound (Discv5.ENREndpoint.X86_64.fields (endpointCallState s).mem (Discv5.ENREndpoint.X86_64.source (endpointCallState s)))
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      Discv5.ENREndpoint.X86_64.fullTrace, prologueTrace, tailLength]
    omega

end Discv5.NodeAdd.X86_64
