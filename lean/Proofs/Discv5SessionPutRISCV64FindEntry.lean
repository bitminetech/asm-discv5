import Proofs.Discv5SessionPutRISCV64Jal
import Equal.Discv5SessionFindRISCV64

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.SessionFind (sessionsOffset slotCount slotSize)
open Discv5.SessionFind.RISCV64 (InputData DataBytes Stable statePointer resultAddress slotData request endpointBytes)

def findEntryState (p : Placement) (s : Machine) (base : Address) : Machine :=
  linkedCall base 17 (preparedArguments p s base) (findTarget base) (findResume base)

theorem linked_memory (base : Address) (i : Index) (s : Machine) (target resume : Address) :
    (linkedCall base i s target resume).mem = s.mem := rfl

theorem find_resume_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (findResume base).toNat = base.toNat + 38 := by
  have bound := entry.callerValid
  change base.toNat + 208 ≤ 2^64 at bound
  exact BitVec.toNat_add_of_lt (by change base.toNat + 38 < 2^64; omega)

theorem find_resume_inside {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (callerCode base).Contains (findResume base) := by
  change base.toNat ≤ (findResume base).toNat ∧ (findResume base).toNat < base.toNat + 208
  rw [find_resume_nat entry]
  omega

theorem find_resume_apart {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ¬ Discv5.SessionFind.RISCV64.InputCode (findTarget base) (findResume base) := by
  intro inside
  have above := entry.below
  have find := find_target_nat entry
  have equal := equal_target_nat entry
  have resume := find_resume_nat entry
  rcases inside with caller | callee
  · change (findTarget base).toNat ≤ (findResume base).toNat ∧
      (findResume base).toNat < (findTarget base).toNat + 140 at caller
    omega
  · change (Discv5.SessionFind.RISCV64.target (findTarget base)).toNat ≤ (findResume base).toNat ∧
      (findResume base).toNat < (Discv5.SessionFind.RISCV64.target (findTarget base)).toNat + 36 at callee
    omega

theorem find_code_lift {base a : Address}
    (hit : Discv5.SessionFind.RISCV64.InputCode (findTarget base) a) : InputCode base a :=
  hit.elim (fun inside => .inr (.inl inside)) (fun inside => .inr (.inr (.inl inside)))

theorem find_stack_shape {p : Placement} {s : Machine} {base : Address}
    (ready : Prepared p s base (preparedArguments p s base)) :
    Discv5.SessionFind.RISCV64.stack (findEntryState p s base) = ⟨(stack s).base, 112⟩ := by
  have sp : stackPointer (findEntryState p s base) = (localStack s).base := by
    unfold stackPointer Discv5.SessionFind.RISCV64.stackPointer findEntryState linkedCall
    simp (config := {decide := true}) only [prepared, read_put_other, ready.stack, Option.getD_some]
  unfold Discv5.SessionFind.RISCV64.stack
  rw [show Discv5.SessionFind.RISCV64.stackPointer (findEntryState p s base) = _ from sp]
  congr 1
  change stackPointer s - 112#64 - 112#64 = stackPointer s - 224#64
  rw [BitVec.sub_eq_add_neg (stackPointer s) 112#64,
    BitVec.sub_eq_add_neg (stackPointer s + -112#64) 112#64,
    BitVec.sub_eq_add_neg (stackPointer s) 224#64, BitVec.add_assoc]
  rfl

theorem find_stack_inside {p : Placement} {s : Machine} {base addr : Address}
    (ready : Prepared p s base (preparedArguments p s base))
    (hit : (Discv5.SessionFind.RISCV64.stack (findEntryState p s base)).Contains addr) :
    (stack s).Contains addr := by
  rw [find_stack_shape ready] at hit
  change (stack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (stack s).base.toNat + 112 at hit
  change (stack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (stack s).base.toNat + 224
  omega

theorem view_byte_from_memory (p : Placement) (s t : Machine) (a : Address)
    (h : t.mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]?) :
    (view p t).byteAt a = (view p s).byteAt a :=
  congrArg (·.getD 0) h

theorem find_data_byte {p : Placement} {s : Machine} {base addr : Address} (entry : Entry p s base)
    (ready : Prepared p s base (preparedArguments p s base))
    (inUse : InputCode base addr ∨ InputData p s addr) :
    (view p (findEntryState p s base)).byteAt addr = (view p s).byteAt addr := by
  have h : (findEntryState p s base).mem = (spillState p s base 11).mem :=
    (linked_memory base 17 (preparedArguments p s base) (findTarget base) (findResume base)).trans ready.memory
  have outside := spill_outside entry 11 (by decide) (p.physical addr)
    (fun a onStack => Ne.symm (stack_physical_apart entry inUse (localStack_inside entry onStack)))
  exact view_byte_from_memory p s (findEntryState p s base) addr
    ((congrArg (fun mem => mem[(p.physical addr).toNat]?) h).trans outside)

theorem find_inputs {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (ready : Prepared p s base (preparedArguments p s base)) :
    let t := findEntryState p s base
    scratch t = scratch s ∧ needle t = needle s ∧ endpoint t = endpoint s ∧ statePointer p t = statePointer p s := by
  intro t
  have sr : scratch t = scratch s := by
    unfold t scratch Discv5.SessionFind.RISCV64.scratch findEntryState linkedCall
    simp (config := {decide := true}) only [prepared, read_put_other, ready.scratch, Option.getD_some]
    rfl
  have nr : needle t = needle s := by
    unfold t needle Discv5.SessionFind.RISCV64.needle findEntryState linkedCall
    simp (config := {decide := true}) only [prepared, read_put_other, ready.needle, Option.getD_some]
    rfl
  have er : endpoint t = endpoint s := by
    unfold t endpoint Discv5.SessionFind.RISCV64.endpoint findEntryState linkedCall
    simp (config := {decide := true}) only [prepared, read_put_other, ready.endpoint, Option.getD_some]
    rfl
  refine ⟨sr, nr, er, ?_⟩
  unfold statePointer
  have ctx : Discv5.SessionFind.RISCV64.context t = Discv5.SessionFind.RISCV64.context s :=
    congrArg (· + 8#64) sr
  rw [ctx]
  apply Discv5.SessionFind.RISCV64.mappedBytes_equal
  intro i hi
  exact find_data_byte entry ready (.inr (.inl (context_span entry i hi)))


theorem find_link {p : Placement} {s : Machine} {base : Address} :
    link (findEntryState p s base) = findResume base := by
  change ((findEntryState p s base).regs.get? .x1).getD 0 = _
  unfold findEntryState linkedCall
  rw [read_put_other _ _ _ _ (by decide), read_put]
  rfl

private theorem find_saved {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (ready : Prepared p s base (preparedArguments p s base)) :
    ∀ i < 13, ∃ value, savedGpr (findEntryState p s base) i = some value := by
  intro i fit
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  have preserve (r : Register) (h : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x1 ∧ r ≠ .x9 ∧
      r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x26 ∧ r ≠ .x2) :
      (findEntryState p s base).regs.get? r = s.regs.get? r := by
    unfold findEntryState linkedCall preparedArguments args5 args4 args3 args2 args1 writeAdvance prepared
    simp only [read_put_other _ _ _ _ h.1, read_put_other _ _ _ _ h.2.1, read_put_other _ _ _ _ h.2.2.1,
      read_put_other _ _ _ _ h.2.2.2.1, read_put_other _ _ _ _ h.2.2.2.2.1,
      read_put_other _ _ _ _ h.2.2.2.2.2.1, read_put_other _ _ _ _ h.2.2.2.2.2.2.1,
      read_put_other _ _ _ _ h.2.2.2.2.2.2.2.1, spill_register 11 r ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2⟩]
  have passes (r : Register) (h : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x1) :
      (findEntryState p s base).regs.get? r = (preparedArguments p s base).regs.get? r := by
    unfold findEntryState linkedCall prepared
    rw [read_put_other _ _ _ _ h.1, read_put_other _ _ _ _ h.2.2,
      read_put_other _ _ _ _ h.2.1, read_put_other _ _ _ _ h.2.1]
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨findResume base, by
      change (findEntryState p s base).regs.get? .x1 = _
      unfold findEntryState linkedCall
      rw [read_put_other _ _ _ _ (by decide), read_put]⟩
  · simpa only [savedGpr, preserve .x8 (by decide)] using entry.saved 1 fit
  · exact ⟨_, (passes .x9 (by decide)).trans ready.savedNeedle⟩
  · exact ⟨_, (passes .x18 (by decide)).trans ready.savedEndpoint⟩
  · exact ⟨_, (passes .x19 (by decide)).trans ready.savedWrite⟩
  · exact ⟨_, (passes .x20 (by decide)).trans ready.savedRead⟩
  · simpa only [savedGpr, preserve .x21 (by decide)] using entry.saved 6 fit
  · simpa only [savedGpr, preserve .x22 (by decide)] using entry.saved 7 fit
  · simpa only [savedGpr, preserve .x23 (by decide)] using entry.saved 8 fit
  · simpa only [savedGpr, preserve .x24 (by decide)] using entry.saved 9 fit
  · simpa only [savedGpr, preserve .x25 (by decide)] using entry.saved 10 fit
  · exact ⟨_, (passes .x26 (by decide)).trans ready.savedScratch⟩
  · simpa only [savedGpr, preserve .x27 (by decide)] using entry.saved 12 fit

theorem find_entry {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (ready : Prepared p s base (preparedArguments p s base)) :
    Discv5.SessionFind.RISCV64.Entry p (findEntryState p s base) (findTarget base) := by
  let t := findEntryState p s base
  obtain ⟨sr, nr, er, state⟩ := find_inputs entry ready
  have state : statePointer p t = statePointer p s := state
  have ctx : Discv5.SessionFind.RISCV64.contextLoan t = Discv5.SessionFind.RISCV64.contextLoan s := by
    change Region.mk (scratch t + 8#64) 8 = Region.mk (scratch s + 8#64) 8
    rw [sr]
  have context : Discv5.SessionFind.RISCV64.context t = Discv5.SessionFind.RISCV64.context s :=
    congrArg (· + 8#64) sr
  have tab : Discv5.SessionFind.RISCV64.tableLoan p t = Discv5.SessionFind.RISCV64.tableLoan p s := by
    change Region.mk (statePointer p t + BitVec.ofNat 64 sessionsOffset) (slotCount * slotSize) =
      Region.mk (statePointer p s + BitVec.ofNat 64 sessionsOffset) (slotCount * slotSize)
    rw [state]
  have id : Discv5.SessionFind.RISCV64.needleLoan t = Discv5.SessionFind.RISCV64.needleLoan s := congrArg (fun a => Region.mk a 32) nr
  have ep : Discv5.SessionFind.RISCV64.endpointLoan t = Discv5.SessionFind.RISCV64.endpointLoan s := congrArg (fun a => Region.mk a 32) er
  have data {a : Address} (loan : DataBytes p t a) : DataBytes p s a := by
    rcases loan with tableMem | idMem | epMem
    · exact .inl (tab ▸ tableMem)
    · exact .inr (.inl (id ▸ idMem))
    · exact .inr (.inr (ep ▸ epMem))
  have input {a : Address} (loan : InputData p t a) : InputData p s a :=
    loan.elim (fun ctxMem => .inl (ctx ▸ ctxMem)) (fun other => .inr (data other))
  have parentFrame : ObserveFrame p s t := (find_call entry ready).2
  have stable {u : Machine} (scan : Stable p t u) : Stable p s u :=
    ⟨parentFrame.1.1.trans scan.1, parentFrame.1.2.trans scan.2⟩
  have findSp : t.regs.get? .x2 = some (localStack s).base := by
    unfold t findEntryState linkedCall
    simp (config := {decide := true}) only [prepared, read_put_other, ready.stack]
  have sp : stackPointer t = (localStack s).base := by
    change (t.regs.get? .x2).getD 0 = _
    rw [findSp]
    rfl
  have grants (addr : Address) (either : InputData p t addr ∨ (Discv5.SessionFind.RISCV64.stack t).Contains addr) :
      Readable p s addr := either.elim (fun h => inputData_readable (input h))
    (fun h => .inr (.inr (find_stack_inside ready h)))
  have stackWrite (addr : Address) (written : (Discv5.SessionFind.RISCV64.stack t).Contains addr) :
      Writable p s addr := .inr (find_stack_inside ready written)
  obtain ⟨findValid, equalValid, findBelow, separate⟩ := find_geometry entry
  have r0 : link t = findResume base := find_link
  have r1 : t.regs.get? .x1 = some (findResume base) := by
    unfold t findEntryState linkedCall
    rw [read_put_other _ _ _ _ (by decide), read_put]
  refine {
    pc := read_put _ _ _
    alignment := find_target_aligned entry
    callerValid := findValid
    calleeValid := equalValid
    calleeBelow := findBelow
    callerLoaded := ?_
    calleeLoaded := ?_
    codeApart := separate
    stackReg := by change t.regs.get? .x2 = some (Discv5.SessionFind.RISCV64.stackPointer t); rw [show Discv5.SessionFind.RISCV64.stackPointer t = _ from sp]; exact findSp
    stackAligned := ?_
    stackLower := ?_
    stackApart := ?_
    contextReg := ?_
    rightReg := ?_
    endpointReg := ?_
    contextValid := ?_
    tableValid := state.symm ▸ entry.tableValid
    needleValid := by change (Discv5.SessionFind.RISCV64.needleLoan t).Valid; rw [id]; exact entry.needleValid
    endpointValid := by change (Discv5.SessionFind.RISCV64.endpointLoan t).Valid; rw [ep]; exact entry.endpointValid
    tableAligned := ?_
    contextAligned := ?_
    linkReg := r0.symm ▸ r1
    linkAligned := ?_
    linkExecutable := r0.symm ▸ entry.platform.execGrant _ (.inl (find_resume_inside entry))
    linkApart := ?_
    saved := find_saved entry ready
    platform := ?_
  }
  · intro i hi
    have member : (findCode base).Contains (findTarget base + BitVec.ofNat 64 i) :=
      Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ findValid i (by change i < 138 at hi; change i < 140; omega)
    exact (find_data_byte entry ready (.inl (.inr (.inl member)))).trans (entry.findLoaded i hi)
  · intro i hi
    have member : (equalCode base).Contains
        (Discv5.SessionFind.RISCV64.target (findTarget base) + BitVec.ofNat 64 i) :=
      Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ equalValid i (by change i < 34 at hi; change i < 36; omega)
    exact (find_data_byte entry ready (.inl (.inr (.inr (.inl member))))).trans (entry.equalLoaded i hi)
  · rw [show Discv5.SessionFind.RISCV64.stackPointer t = _ from sp, localStack_nat entry]
    have a := entry.stackAligned
    have b := entry.stackLower
    omega
  · rw [show Discv5.SessionFind.RISCV64.stackPointer t = _ from sp, localStack_nat entry]
    have b := entry.stackLower
    omega
  · intro addr stack
    have physical := entry.stackApart addr (find_stack_inside ready stack)
    exact ⟨fun code => physical.1 (find_code_lift code), fun a => physical.2.1 (input a)⟩
  · change t.regs.get? .x10 = some (scratch t)
    rw [sr]
    unfold t findEntryState linkedCall
    simp (config := {decide := true}) only [prepared, read_put_other, ready.scratch]
  · change t.regs.get? .x11 = some (needle t)
    rw [nr]
    unfold t findEntryState linkedCall
    simp (config := {decide := true}) only [prepared, read_put_other, ready.needle]
  · change t.regs.get? .x12 = some (endpoint t)
    rw [er]
    unfold t findEntryState linkedCall
    simp (config := {decide := true}) only [prepared, read_put_other, ready.endpoint]
  · change (scratch t).toNat + 16 ≤ 2^64
    rw [sr]
    have := entry.contextValid
    omega
  · change (statePointer p t + BitVec.ofNat 64 sessionsOffset).toNat % 8 = 0
    rw [state]
    exact entry.tableAligned
  · rw [context]
    change (scratch s + 8#64).toNat % 8 = 0
    have v := entry.contextValid
    rw [BitVec.toNat_add_of_lt (by change (scratch s).toNat + 8 < 2^64; omega)]
    change ((scratch s).toNat + 8) % 8 = 0
    have a := entry.scratchAligned
    omega
  · rw [r0, find_resume_nat entry]
    have a := entry.aligned
    omega
  · refine ⟨r0.symm ▸ find_resume_apart entry, ?_⟩
    intro i hi stack
    have loc : Span (callerCode base) (findResume base) 4 := body_span entry.callerValid
      (off := 38) (width := 4) (by decide)
    have occupies := loc i hi
    have physical := entry.stackApart _ (find_stack_inside ready stack)
    exact physical.1 (.inl (show (callerCode base).Contains (link t + BitVec.ofNat 64 i) from r0.symm ▸ occupies))
  · refine {
      user := (parentFrame.1.1.registers .cur_privilege rfl).trans entry.platform.user
      profile := fun u safe => entry.platform.profile u (stable safe).1
      fetchRam := ?_
      bytesRam := fun u safe a loan => entry.platform.bytesRAM u (stable safe) a (inputData_readable (.inr (data loan)))
      markerRam := ?_
      contextRam := ?_
      stackReadRam := ?_
      stackWriteRam := ?_
      readAddress := fun u safe a loan => entry.platform.address u (stable safe) a (grants a loan)
      dataProfile := fun u safe => entry.platform.dataProfile u (stable safe)
      execGrant := fun a loan => entry.platform.execGrant a (find_code_lift loan)
      readGrant := fun a loan => entry.platform.readGrant a (grants a loan)
      writeGrant := fun a loan => entry.platform.writeGrant a (stackWrite a loan)
      normal := fun a loan => entry.platform.ordinary a (.inr (.inr (stackWrite a loan)))
      contiguous := ?_
      disjoint := ?_
      distinct := fun a b ha hb => entry.platform.distinct a b (stackWrite a ha) (stackWrite b hb)
    }
    · intro u safe addr width shape code
      exact entry.platform.fetchRAM u (stable safe) addr width shape
        (code.elim (fun a => .inr (.inl a)) (fun a => .inr (.inr (.inl a))))
    · intro u safe addr span aligned
      exact entry.platform.wordRAM u (stable safe) addr
        (fun i hi => .inr (.inl (by change (Discv5.SessionFind.RISCV64.tableLoan p s).Contains _; rw [← tab]; exact span i hi))) aligned
    · intro u safe
      rw [context]
      apply entry.platform.wordRAM u (stable safe) _ (fun i hi => .inl (.inl (context_span entry i hi)))
      change (scratch s + 8#64).toNat % 8 = 0
      have v := entry.contextValid
      rw [BitVec.toNat_add_of_lt (by change (scratch s).toNat + 8 < 2^64; omega)]
      change ((scratch s).toNat + 8) % 8 = 0
      have a := entry.scratchAligned
      omega
    · intro u safe addr span aligned
      exact entry.platform.wordRAM u (stable safe) addr (fun i hi => grants _ (.inr (span i hi))) aligned
    · intro u safe addr span aligned
      exact entry.platform.writeWord u (stable safe) addr (fun i hi => stackWrite _ (span i hi)) aligned
    · intro addr span aligned
      exact entry.platform.contiguous addr (fun i hi => stackWrite _ (span i hi)) aligned
    · intro a b either written
      exact stack_physical_apart entry
        (either.elim (fun h => .inl (find_code_lift h)) (fun h => .inr (input h)))
        (find_stack_inside ready written)

end Discv5.SessionPut.RISCV64
