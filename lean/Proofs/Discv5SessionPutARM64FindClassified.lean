import Proofs.Discv5SessionPutARM64FindTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

 theorem FindClassified.append {base stop : Address} {s u t : State}
    {left right : List Discv5.SessionFind.ARM64.Access}
    (head : FindClassified base stop s left u) (tail : FindClassified base stop u right t) :
    FindClassified base stop s (left ++ right) t := by
  induction head with
  | done => exact tail
  | next live inside fetch valid _ ih => exact .next live inside fetch valid (ih tail)

theorem find_single_classified {base stop : Address} {s t : State} {event : Discv5.SessionFind.ARM64.Access}
    (run : Discv5.SessionFind.ARM64.Replay base stop s [event] t)
    (site : Discv5.SessionFind.ARM64.Site) (loaded : Discv5.SessionFind.ARM64.ImageLoaded base s.mem)
    (pc : s.pc = Discv5.SessionFind.ARM64.sitePC base site) : FindClassified base stop s [event] t := by
  cases run with
  | @next current final i tail live inside fetched rest =>
    cases rest with
    | done => exact .next live inside fetched (find_fetched_instruction_member loaded site pc fetched) (.done _)

theorem compare_single_classified {base stop cb : Address} {s t : State} {event : Discv5.SessionFind.ARM64.Access}
    (run : Discv5.SessionFind.ARM64.Replay base stop s [event] t)
    (index : Nat) (bound : index < Discv5.Model.ByteEqual.Image.arm64Words.length)
    (loaded : Discv5.Model.ByteEqual.ARM64.ImageLoaded cb s.mem)
    (pc : s.pc = cb + BitVec.ofNat 64 (4*index)) : FindClassified base stop s [event] t := by
  cases run with
  | @next current final i tail live inside fetched rest =>
    cases rest with
    | done => exact .next live inside fetched (compare_fetched_instruction_member loaded index bound pc fetched) (.done _)

theorem cursor_single_classified {initial s t : State} {i : Discv5.SessionFind.ARM64.Site} {event : Discv5.SessionFind.ARM64.Access}
    (entry : Discv5.SessionFind.ARM64.Entry initial) (cursor : Discv5.SessionFind.ARM64.Cursor initial i s)
    (run : Discv5.SessionFind.ARM64.Replay initial.pc (Discv5.SessionFind.ARM64.returnPC initial) s [event] t) :
    FindClassified initial.pc (Discv5.SessionFind.ARM64.returnPC initial) s [event] t := by
  have loaded := Discv5.SessionFind.ARM64.caller_image_after_pushes entry
    (bytes := Discv5.Bucket.ARM64.savedBytes initial 6) (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  exact find_single_classified run i (cursor.mem.symm ▸ loaded) cursor.pc

theorem find_classified_saves {s : State} (entry : Discv5.SessionFind.ARM64.Entry s)
    (n : Nat) (bound : n ≤ 5) :
    FindClassified s.pc (Discv5.SessionFind.ARM64.returnPC s)
      (Discv5.Bucket.ARM64.pushed s 1) (Discv5.Bucket.ARM64.saveTrace s n)
      (Discv5.Bucket.ARM64.pushed s (n+1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have positive : 0 < n+1 := by omega
    have fit : n+1 < 6 := by omega
    have loaded := Discv5.SessionFind.ARM64.caller_image_after_pushes entry
      (bytes := Discv5.Bucket.ARM64.savedBytes s (n+1)) (by rw [Discv5.Bucket.ARM64.saved_length]; omega)
    have step := find_single_classified (Discv5.SessionFind.ARM64.save_next entry (n+1) positive fit)
      ⟨n+2,by omega⟩ loaded rfl
    exact (ih (by omega)).append step

theorem find_first_pushed_image {s : State} (entry : Discv5.SessionFind.ARM64.Entry s) :
    Discv5.SessionFind.ARM64.ImageLoaded s.pc (Discv5.Bucket.ARM64.firstPushed s).mem := by
  have mem : (Discv5.Bucket.ARM64.firstPushed s).mem =
      s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 1) := by rfl
  rw [mem]
  exact Discv5.SessionFind.ARM64.caller_image_after_pushes entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)

theorem find_classified_setup {s : State} (entry : Discv5.SessionFind.ARM64.Entry s) :
    FindClassified s.pc (Discv5.SessionFind.ARM64.returnPC s) s
      (Discv5.Bucket.ARM64.setupTrace s) (Discv5.Bucket.ARM64.pushed s 6) := by
  have first := find_single_classified (Discv5.SessionFind.ARM64.initial_pair entry) 0 entry.callerImage (by simp [Discv5.SessionFind.ARM64.sitePC])
  have second := find_single_classified (Discv5.SessionFind.ARM64.assign_fp entry) 1 (find_first_pushed_image entry) rfl
  exact first.append (second.append (find_classified_saves entry 5 (by decide)))
end Discv5.SessionPut.ARM64

namespace Discv5.SessionFind.ARM64
set_option linter.unusedSimpArgs false
open Arm64 Discv5.Baseline
open Discv5.SessionPut.ARM64
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)
theorem classified_prepare_context {s : State} (entry : Entry s) :
    ∃ t, FindClassified s.pc (returnPC s) s (contextTrace s) t ∧ Cursor s 11 t ∧
      t.readReg64 (.gpr 19) = needle s ∧ t.readReg64 (.gpr 20) = endpoint s ∧
      t.readReg64 (.gpr 21) = s.mem.read64 (context s) := by
  let first := pushed s 6
  have firstCursor : Cursor s 7 first := by
    have stackBase : (Discv5.Bucket.ARM64.stack s).base = (stack s).base := rfl
    have memory : first.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base
        (Discv5.Bucket.ARM64.savedBytes s 6) := rfl
    have sp : first.sp = (Discv5.Bucket.ARM64.stack s).base := rfl
    have pc : first.pc = sitePC s.pc 7 := rfl
    rw [stackBase] at memory sp
    have running : first.status = .Running := by
      change s.status = .Running
      exact entry.running
    have stored : first.mem = spilled s := by
      unfold spilled
      exact memory
    refine ⟨pc, running, stored, sp, ?_⟩
    refine ⟨?_, ?_⟩
    · unfold first pushed ambient
      rfl
    · intro r keep
      have avoid (h : r = 29#5) : False := by
        subst r
        contradiction
      by_cases zr : r = 31#5
      · subst r
        rfl
      · have neqZero : (r == 31#5) = false := beq_eq_false_iff_ne.mpr zr
        simp only [first, pushed, State.readReg64, State.setPC, State.setMem, State.writeReg64,
          RegFile.read, RegFile.write, neqZero, Bool.false_eq_true, if_false]
        simp
        intro bad
        exact (avoid bad).elim
  let t8 := writeAt first 28 (first.readReg64 .x0) (sitePC s.pc 8)
  let t9 := writeAt t8 19 (t8.readReg64 .x1) (sitePC s.pc 9)
  have move8 := firstCursor.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  have c8 : Cursor s 8 t8 := move8.2
  have move9 := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  have c9 : Cursor s 9 t9 := move9.2
  let t10 := writeAt t9 20 (t9.readReg64 .x2) (sitePC s.pc 10)
  have move10 := c9.moveAt (j := 10) entry 20 2 (by decide) (by decide) rfl rfl
  have c10 : Cursor s 10 t10 := move10.2
  have contextAddress : t10.readReg64 (.gpr 28) + 8#64 = context s := by
    unfold t10 t9 t8
    rw [write_other _ _ _ _ _ (by decide), write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide)]
    rfl
  have readable : t10.mem.canRead (context s) 8 = true := by
    rw [c10.mem]
    exact (context_spill entry).1
  let t11 := writeAt t10 21 (t10.mem.read64 (context s)) (sitePC s.pc 11)
  have load := c10.loadWordAt (j := 11) entry 21 28 8 (context s) (by decide) (by decide) contextAddress readable rfl rfl
  have c11 : Cursor s 11 t11 := load.2
  refine ⟨t11, (find_classified_setup entry).append ((cursor_single_classified entry firstCursor move8.1).append ((cursor_single_classified entry c8 move9.1).append ((cursor_single_classified entry c9 move10.1).append (cursor_single_classified entry c10 load.1)))), c11, rfl, rfl, ?_⟩
  rw [write_same _ _ _ _ (by decide), c10.mem]
  exact (context_spill entry).2


private theorem classified_keepPiece (entry : Entry initial) (i j : Site) (cursor : Cursor initial i s)
    (before after : Address) (part : BitVec 16) (shift : Nat)
    (code : instructions[i.val]! = .moveWide .W64 .MOVK (.gpr 9) part shift)
    (atReg : s.readReg64 (.gpr 9) = before)
    (value : (before &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift) = after)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s 9 after (sitePC initial.pc j)
    FindClassified initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  have step := cursor.write entry (j := j) (access := none) 9 after (by decide) ?_ ?_
  refine ⟨cursor_single_classified entry cursor step.1,step.2⟩
  · rw [code]
    change writeAt s 9
        ((s.readReg64 (.gpr 9) &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift))
        (s.pc + 4#64) = _
    rw [atReg, value, cursor.pc, site_add _ i j _ next]
  · rw [code]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc


theorem classified_prepare_offset {s start : State} (entry : Entry s) (c11 : Cursor s 11 start) :
    ∃ t, FindClassified s.pc (returnPC s) start (offsetTrace s.pc) t ∧ Cursor s 15 t ∧
      t.readReg64 (.gpr 9) = BitVec.ofNat 64 sessionsOffset ∧
      ∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = start.readReg64 (.gpr r) := by
  let t11 := start
  let t12 := writeAt t11 9 0xdb0 (sitePC s.pc 12)
  let t13 := writeAt t12 9 0x30db0 (sitePC s.pc 13)
  let t14 := writeAt t13 9 0x30db0 (sitePC s.pc 14)
  let t15 := writeAt t14 9 0x30db0 (sitePC s.pc 15)
  have movz := c11.constantAt (j := 12) entry 9 0xdb0 (by decide) (by decide) rfl rfl
  have c12 : Cursor s 12 t12 := movz.2
  have movk1 := classified_keepPiece entry 12 13 c12 0xdb0 0x30db0 3 16 rfl rfl rfl rfl
  have c13 : Cursor s 13 t13 := movk1.2
  have movk2 := classified_keepPiece entry 13 14 c13 0x30db0 0x30db0 0 32 rfl rfl rfl rfl
  have c14 : Cursor s 14 t14 := movk2.2
  have movk3 := classified_keepPiece entry 14 15 c14 0x30db0 0x30db0 0 48 rfl rfl rfl rfl
  have c15 : Cursor s 15 t15 := movk3.2
  refine ⟨t15, (cursor_single_classified entry c11 movz.1).append (movk1.1.append (movk2.1.append movk3.1)), c15, ?_, ?_⟩
  · exact write_same _ _ _ _ (by decide)
  · intro r outside
    exact (write_other t14 9 r 0x30db0 (sitePC s.pc 15) outside).trans
      ((write_other t13 9 r 0x30db0 (sitePC s.pc 14) outside).trans
      ((write_other t12 9 r 0x30db0 (sitePC s.pc 13) outside).trans
        (write_other t11 9 r 0xdb0 (sitePC s.pc 12) outside)))


theorem classified_prepare {s : State} (entry : Entry s) :
    ∃ t, FindClassified s.pc (returnPC s) s (prepareTrace s) t ∧ LoopState s t 17 0 slotCount := by
  obtain ⟨t11, prefixRun, c11, need, ep, word⟩ := classified_prepare_context entry
  obtain ⟨t15, offsets, c15, constant, keeps⟩ := classified_prepare_offset entry c11
  have stateWord : t15.readReg64 (.gpr 21) = s.mem.read64 (context s) :=
    (keeps 21 (by decide)).trans word
  let t16 := writeAt t15 21 (table s) (sitePC s.pc 16)
  have addition : Replay s.pc (returnPC s) t15 [event s.pc 15] t16 ∧ Cursor s 16 t16 := by
    apply c15.write entry 21 _ (by decide)
    · change execInstWithSvc noSyscalls (.addSubShift .W64 .ADD (.gpr 21) (.gpr 21) (.gpr 9) .LSL 0) t15 = _
      have flags : (evalAddSub .W64 .ADD (t15.readReg64 (.gpr 21)) (t15.readReg64 (.gpr 9)) none).2 = none := rfl
      simp only [execInstWithSvc, execAddSubShift, shiftVal, shift64, show (0 : Nat) % 64 = 0 from rfl,
        BitVec.shiftLeft_zero, State.readReg]
      rw [Discv5.Model.Closer.ARM64.add_exact, flags, stateWord]
      have here : t15.pc + 4#64 = sitePC s.pc 16 := c15.pc.symm ▸ site_add s.pc 15 16 4#64 rfl
      change writeAt t15 21 (s.mem.read64 (context s) + t15.readReg64 (.gpr 9)) (t15.pc + 4#64) = _
      rw [here, constant]
      rfl
    · exact congrArg (fun ip => (⟨ip, none, none⟩ : Access)) c15.pc
  let t17 := writeAt t16 22 256 (sitePC s.pc 17)
  have count := addition.2.constantAt (j := 17) entry 22 256 (by decide) (by decide) rfl rfl
  have retains (r : BitVec 5) (not21 : r ≠ 21#5) (not22 : r ≠ 22#5) :
      t17.readReg64 (.gpr r) = t15.readReg64 (.gpr r) :=
    (write_other t16 22 r 256 (sitePC s.pc 17) not22).trans
      (write_other t15 21 r (table s) (sitePC s.pc 16) not21)
  have path := prefixRun.append (offsets.append ((cursor_single_classified entry c15 addition.1).append (cursor_single_classified entry addition.2 count.1)))
  refine ⟨t17, ?_, count.2,
    (retains 19 (by decide) (by decide)).trans ((keeps 19 (by decide)).trans need),
    (retains 20 (by decide) (by decide)).trans ((keeps 20 (by decide)).trans ep), ?_, ?_⟩
  · simpa only [prepareTrace, contextTrace, offsetTrace, List.append_assoc] using path
  · unfold t17 t16
    rw [write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide)]
    change table s = table s + 0#64
    exact (BitVec.add_zero _).symm
  · exact write_same _ _ _ _ (by decide)


open Discv5.Bucket.ARM64 (offset_in)
private theorem classified_equal_compatible (base callee : Address) (s : State) (i : Fin 11) :
    let op := Discv5.Model.ByteEqual.ARM64.instructions[i.val]!
    ((program base).evalInst op s = (Discv5.Model.ByteEqual.ARM64.program callee).evalInst op s) ∧
    observe s op =
      (let e := Discv5.Model.ByteEqual.ARM64.observe op s
       ⟨e.1, e.2.map (fun a => (a, 1)), none⟩) := by
  have ix : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
    i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  rcases ix with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]; exact ⟨rfl, rfl⟩


private theorem classified_inline_equal {initial s t : State} {trace : List Discv5.Model.ByteEqual.ARM64.Observation}
    (entry : Entry initial)
    (callee : Discv5.Model.ByteEqual.ARM64.Replay (target initial.pc) s trace t) :
    FindClassified initial.pc (returnPC initial) s
      (trace.map (fun e => ⟨e.1, e.2.map (fun a => (a, 1)), none⟩)) t := by
  induction callee with
  | done => exact .done _
  | @next before after tail i atPC live fetched _ ih =>
    have bound : 4 * i.val < (calleeCode initial).size := by
      change 4 * i.val < 44
      have := i.isLt
      omega
    have inside : (calleeCode initial).Contains before.pc := by
      rw [atPC]
      exact offset_in entry.calleeValid bound
    have compatible := classified_equal_compatible initial.pc (target initial.pc) before i
    simp only [List.map_cons, ← compatible.2]
    have member : Discv5.Model.ByteEqual.ARM64.instructions[i.val]! ∈ Discv5.Model.ByteEqual.ARM64.instructions := by
      have fit : i.val < Discv5.Model.ByteEqual.ARM64.instructions.length := i.isLt
      rw [getElem!_pos Discv5.Model.ByteEqual.ARM64.instructions i.val fit]
      exact List.getElem_mem fit
    have valid : findLinkedInstruction _ := Or.inr member
    exact .next live (fun eq => entry.returnOutside.2 (eq ▸ inside)) fetched valid (compatible.1.symm ▸ ih)



open Discv5.Bucket.ARM64 (saved_length)
private theorem equal_frame {s t : State} (kept : Discv5.Model.ByteEqual.ARM64.Preserves s t) :
    CoreFrame s t := by
  have ambientEq := congrArg ARM64.ambient kept.ambientEq
  refine ⟨ambientEq, ?_⟩
  intro i preserved
  have allowed (r : BitVec 5) (h : clobbered r = true) : i ≠ r := by
    intro same
    subst i
    rw [h] at preserved
    contradiction
  by_cases zero : i = 31#5
  · subst i
    rfl
  · simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr zero,
      Bool.false_eq_true, if_false] using kept.registers i
      (allowed 0 rfl) (allowed 1 rfl) (allowed 2 rfl) (allowed 3 rfl) (allowed 4 rfl) (allowed 5 rfl)

private theorem equal_read {s t : State} (kept : Discv5.Model.ByteEqual.ARM64.Preserves s t)
    (i : BitVec 5) (lo : 5 < i.toNat) (valid : i ≠ 31#5) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  have neq (j : BitVec 5) (small : j.toNat ≤ 5) : i ≠ j := by
    intro eq
    rw [eq] at lo
    omega
  simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr valid,
    Bool.false_eq_true, if_false] using kept.registers i
    (neq 0 (by decide)) (neq 1 (by decide)) (neq 2 (by decide))
    (neq 3 (by decide)) (neq 4 (by decide)) (neq 5 (by decide))

private theorem slot_field_valid {initial : State} (entry : Entry initial) {index : Nat}
    (listed : index < slotCount) (ep : Bool) :
    (Region.mk (slotAddress (table initial) index + fieldOffset ep) 32).Valid := by
  have extent := table_valid entry
  change (table initial).toNat + slotCount * slotSize ≤ 2^64 at extent
  unfold slotCount at extent listed
  unfold slotSize at extent
  have inside : index * 112 < 2^64 := by omega
  have slotNat : (slotAddress (table initial) index).toNat = (table initial).toNat + index * 112 := by
    unfold slotAddress slotSize
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inside, Nat.mod_eq_of_lt (by omega)]
  change (slotAddress (table initial) index + fieldOffset ep).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add, slotNat]
  have field : (fieldOffset ep).toNat ≤ 32 := by cases ep <;> decide
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem classified_call_compare {initial s : State} (callee : CheckedCompare) (entry : Entry initial) (ep : Bool) (cursor : Cursor initial (compareSite ep) s)
    (index : Nat) (listed : index < slotCount)
    (active : occupied initial.mem (slotAddress (table initial) index) = true)
    (left : s.readReg64 .x0 = slotAddress (table initial) index + fieldOffset ep)
    (right : s.readReg64 .x1 = peer initial ep)
    (length : s.readReg64 .x2 = 32#64) :
    ∃ t, FindClassified initial.pc (returnPC initial) s
      (⟨sitePC initial.pc (compareSite ep), none, none⟩ ::
        compareEvents initial.pc (slotAddress (table initial) index + fieldOffset ep) (peer initial ep)) t ∧
      Cursor initial (afterCompare ep) t ∧
      t.readReg64 .x0 = Discv5.Reference.byteEqual (slotBytes initial index ep) (inputBytes initial ep) 32 ∧
      ∀ i : BitVec 5, 5 < i.toNat → i ≠ 30#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  let entered := writeAt s 30 (resume initial.pc ep) (target initial.pc)
  have branch : (program initial.pc).evalInst instructions[(compareSite ep).val]! s = entered := by
    have effect : (program initial.pc).evalInst instructions[(compareSite ep).val]! s =
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + displacement ep)) := by cases ep <;> rfl
    rw [effect, cursor.pc, branch_target, branch_resume]
    rfl
  have head := cursor.instruction entry branch
    (show observe s instructions[(compareSite ep).val]! = ⟨sitePC initial.pc (compareSite ep), none, none⟩ from by
      have e : observe s instructions[(compareSite ep).val]! = ⟨s.pc, none, none⟩ := by cases ep <;> rfl
      rw [e, cursor.pc])
  have eleft : entered.regs.read 0#5 = slotAddress (table initial) index + fieldOffset ep :=
    (write_other s 30 0 _ _ (by decide)).trans left
  have eright : entered.regs.read 1#5 = peer initial ep :=
    (write_other s 30 1 _ _ (by decide)).trans right
  have esize : entered.regs.read 2#5 = 32#64 :=
    (write_other s 30 2 _ _ (by decide)).trans length
  have emem : entered.mem = spilled initial := cursor.mem
  have image : Discv5.Model.ByteEqual.ARM64.ImageLoaded entered.pc entered.mem := by
    change Discv5.Model.ByteEqual.ARM64.ImageLoaded (target initial.pc) entered.mem
    rw [emem]
    exact callee_image_after_pushes entry (by rw [saved_length]; decide)
  have aRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 0#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eleft, emem]
    cases ep
    · exact fun i hi => (identifier_spill entry listed active i hi).1
    · exact fun i hi => (endpoint_slot_spill entry listed active i hi).1
  have bRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 1#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eright, emem]
    cases ep
    · exact fun i hi => (needle_spill entry i hi).1
    · exact fun i hi => (endpoint_spill entry i hi).1
  have savedLink : entered.regs.read 30#5 = resume initial.pc ep := write_same s 30 _ _ (by decide)
  have returnSite : resume initial.pc ep = sitePC initial.pc (afterCompare ep) := rfl
  have callerImage : ImageLoaded initial.pc entered.mem := by
    rw [emem]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have outside (i : Fin 11) : entered.regs.read 30#5 ≠ entered.pc + BitVec.ofNat 64 (4 * i.val) := by
    intro eq
    have caller : (callerCode initial).Contains (resume initial.pc ep) :=
      offset_in entry.callerValid (by change 4 * (afterCompare ep).val < 168; cases ep <;> decide)
    have calleePC : (calleeCode initial).Contains (entered.pc + BitVec.ofNat 64 (4 * i.val)) :=
      offset_in entry.calleeValid (by change 4 * i.val < 44; have := i.isLt; omega)
    exact entry.separateCode _ calleePC ((savedLink.symm.trans eq) ▸ caller)
  have checkedEntry : Discv5.Requirements.ByteEqual.ARM64.Entry entered := by
    refine ⟨image, entry.calleeValid, cursor.live, ?_, ?_, aRead, bRead, ?_, ?_, ?_, outside⟩
    · unfold Discv5.Requirements.ByteEqual.ARM64.leftExtent Discv5.Requirements.ByteEqual.ARM64.left
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eleft, esize]
      exact slot_field_valid entry listed ep
    · unfold Discv5.Requirements.ByteEqual.ARM64.rightExtent Discv5.Requirements.ByteEqual.ARM64.right
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eright, esize]
      cases ep
      · exact entry.needleValid
      · exact entry.endpointValid
    · change s.sp.toNat % 16 = 0
      rw [cursor.sp]
      exact stack_aligned entry
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage (afterCompare ep)).1
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage (afterCompare ep)).2.1
  obtain ⟨exec, _, returned, _⟩ :=
    Discv5.Model.ByteEqual.ARM64.replay entered image cursor.live aRead bRead
  let t := Discv5.Model.ByteEqual.ARM64.executeCall entered
  have checkedCompletion : Discv5.Requirements.ByteEqual.ARM64.Completed entered t
      (Discv5.Model.ByteEqual.ARM64.callTrace entered.pc (entered.regs.read 0#5)
        (entered.regs.read 1#5) (entered.regs.read 2#5).toNat) :=
    ⟨exec, returned⟩
  have value := callee.reference entered t _ checkedEntry checkedCompletion
  change t.regs.read 0#5 = Discv5.Requirements.ByteEqual.ARM64.referenceResult entered at value
  unfold Discv5.Requirements.ByteEqual.ARM64.referenceResult Discv5.Requirements.ByteEqual.ARM64.left
    Discv5.Requirements.ByteEqual.ARM64.right Discv5.Requirements.ByteEqual.ARM64.count at value
  obtain ⟨returnVerified, kept, _⟩ := callee.abi entered t _ checkedEntry checkedCompletion
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have native := classified_inline_equal entry exec
    rw [eleft, eright, esize] at native
    exact (cursor_single_classified entry cursor head).append native
  · change t.pc = entered.regs.read 30#5 at returnVerified
    rw [savedLink] at returnVerified
    exact ⟨returnVerified, kept.status.trans cursor.live, kept.memory.trans emem, kept.stack.trans cursor.sp,
      cursor.frame.trans ((core_write s 30 _ _ (by decide)).trans (equal_frame kept))⟩
  · rw [eleft, eright, esize, emem] at value
    refine value.trans ?_
    unfold Discv5.Reference.byteEqual
    congr 1
    simp only [List.all_eq_true, List.mem_range, show (32#64).toNat = 32 from rfl, beq_iff_eq]
    apply propext
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    have cellA : (spilled initial).read8 (slotAddress (table initial) index + fieldOffset ep + BitVec.ofNat 64 i) =
        slotBytes initial index ep i := by
      cases ep
      · exact (identifier_spill entry listed active i hi).2
      · exact (endpoint_slot_spill entry listed active i hi).2
    have cellB : (spilled initial).read8 (peer initial ep + BitVec.ofNat 64 i) = inputBytes initial ep i := by
      cases ep
      · exact (needle_spill entry i hi).2
      · exact (endpoint_spill entry i hi).2
    rw [cellA, cellB]
  · intro i lo valid
    by_cases zr : i = 31#5
    · subst i
      rfl
    · exact (equal_read kept i lo zr).trans (write_other s 30 i _ _ valid)


private theorem zeroTest (s : State) (i : Nat) (ep : Bool) :
    (fieldResult s i ep == 0#64) = !(fieldMatches s i ep) := by
  unfold fieldMatches fieldResult Discv5.Reference.byteEqual
  split <;> rfl

theorem classified_compare_identifier {initial s : State} (callee : CheckedCompare) (entry : Entry initial)
    {i n : Nat} (listed : i < slotCount)
    (active : occupied initial.mem (slotAddress (table initial) i) = true)
    (ready : LoopState initial s 19 i n) :
    ∃ t, FindClassified initial.pc (returnPC initial) s (idTrace initial (slotAddress (table initial) i)) t ∧
      LoopState initial t (if fieldMatches initial i false then 24 else 31) i n := by
  obtain ⟨h19, c20⟩ := ready.cursor.moveAt (j := 20) entry 0 21 (by decide) (by decide) rfl rfl
  obtain ⟨h20, c21⟩ := c20.moveAt (j := 21) entry 1 19 (by decide) (by decide) rfl rfl
  obtain ⟨h21, c22⟩ := c21.constantAt (j := 22) entry 2 32 (by decide) (by decide) rfl rfl
  obtain ⟨u, called, resumeAt, value, high⟩ := classified_call_compare callee entry false c22 i listed active
    (by change s.readReg64 (.gpr 21) = slotAddress (table initial) i + 0#64; rw [BitVec.add_zero]; exact ready.slot)
    ready.needle rfl
  have sameNeedle := (high 19 (by decide) (by decide)).trans ready.needle
  have sameEndpoint := (high 20 (by decide) (by decide)).trans ready.endpoint
  have sameSlot := (high 21 (by decide) (by decide)).trans ready.slot
  have sameCount := (high 22 (by decide) (by decide)).trans ready.count
  have test : (u.readReg .W64 .x0 == 0#64) = !(fieldMatches initial i false) := by
    change (u.readReg64 .x0 == 0#64) = _
    rw [value]
    exact zeroTest initial i false
  have first := (cursor_single_classified entry ready.cursor h19).append ((cursor_single_classified entry c20 h20).append ((cursor_single_classified entry c21 h21).append called))
  cases equal : fieldMatches initial i false
  · obtain ⟨h23, cursor⟩ := resumeAt.cbzAt (j := 31) entry .W64 0 32 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨u.setPC (sitePC initial.pc 31), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using first.append (cursor_single_classified entry resumeAt h23)
    · exact ⟨cursor, sameNeedle, sameEndpoint, sameSlot, sameCount⟩
  · obtain ⟨h23, cursor⟩ := resumeAt.cbzAt (j := 24) entry .W64 0 32 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨u.setPC (sitePC initial.pc 24), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using first.append (cursor_single_classified entry resumeAt h23)
    · exact ⟨cursor, sameNeedle, sameEndpoint, sameSlot, sameCount⟩

theorem classified_compare_endpoint {initial s : State} (callee : CheckedCompare) (entry : Entry initial)
    {i n : Nat} (listed : i < slotCount)
    (active : occupied initial.mem (slotAddress (table initial) i) = true)
    (ready : LoopState initial s 24 i n) :
    ∃ t, FindClassified initial.pc (returnPC initial) s
      (endpointTrace initial (slotAddress (table initial) i) ++
        if fieldMatches initial i true then [event initial.pc 29, event initial.pc 30] else []) t ∧
      (if fieldMatches initial i true then Cursor initial 35 t ∧
          t.readReg64 .x0 = slotAddress (table initial) i
        else LoopState initial t 31 i n) := by
  obtain ⟨h24, c25⟩ := ready.cursor.addAt (j := 25) entry 0 21 32 (by decide) (by decide) rfl rfl
  obtain ⟨h25, c26⟩ := c25.moveAt (j := 26) entry 1 20 (by decide) (by decide) rfl rfl
  obtain ⟨h26, c27⟩ := c26.constantAt (j := 27) entry 2 32 (by decide) (by decide) rfl rfl
  obtain ⟨u, called, resumeAt, value, high⟩ := classified_call_compare callee entry true c27 i listed active
    (congrArg (· + 32#64) ready.slot) ready.endpoint rfl
  have test : (u.readReg .W64 .x0 == 0#64) = !(fieldMatches initial i true) := by
    change (u.readReg64 .x0 == 0#64) = _
    rw [value]
    exact zeroTest initial i true
  have first := (cursor_single_classified entry ready.cursor h24).append ((cursor_single_classified entry c25 h25).append ((cursor_single_classified entry c26 h26).append called))
  have slot := (high 21 (by decide) (by decide)).trans ready.slot
  cases equal : fieldMatches initial i true
  · obtain ⟨h28, cursor⟩ := resumeAt.cbzAt (j := 31) entry .W64 0 12 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨u.setPC (sitePC initial.pc 31), ?_, ?_⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using first.append (cursor_single_classified entry resumeAt h28)
    · exact ⟨cursor, (high 19 (by decide) (by decide)).trans ready.needle,
        (high 20 (by decide) (by decide)).trans ready.endpoint, slot,
        (high 22 (by decide) (by decide)).trans ready.count⟩
  · obtain ⟨h28, c29⟩ := resumeAt.cbzAt (j := 29) entry .W64 0 12 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    obtain ⟨h29, c30⟩ := c29.moveAt (j := 30) entry 0 21 (by decide) (by decide) rfl rfl
    obtain ⟨h30, c35⟩ := c30.jumpAt (j := 35) entry 20 rfl rfl
    let moved := writeAt (u.setPC (sitePC initial.pc 29)) 0 (u.readReg64 (.gpr 21)) (sitePC initial.pc 30)
    refine ⟨moved.setPC (sitePC initial.pc 35), ?_, ?_⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, event, List.append_assoc] using
        first.append ((cursor_single_classified entry resumeAt h28).append ((cursor_single_classified entry c29 h29).append (cursor_single_classified entry c30 h30)))
    · refine ⟨c35, ?_⟩
      change moved.readReg64 .x0 = _
      exact (write_same _ _ _ _ (by decide)).trans slot

theorem classified_probe {initial s : State} (callee : CheckedCompare) (entry : Entry initial) {i n : Nat}
    (listed : i < slotCount) (ready : LoopState initial s 17 i n) :
    ∃ t, FindClassified initial.pc (returnPC initial) s
      (probeTrace initial i ++
        if qualifies (request initial) (endpointBytes initial) (slotData initial i) then
          [event initial.pc 29, event initial.pc 30] else []) t ∧
      (if qualifies (request initial) (endpointBytes initial) (slotData initial i) then
        Cursor initial 35 t ∧ t.readReg64 .x0 = slotAddress (table initial) i
       else LoopState initial t 31 i n) := by
  let p := slotAddress (table initial) i
  let marker := initial.mem.read64 (p + 64#64)
  have readable : s.mem.canRead (p + 64#64) 8 = true := by
    rw [ready.cursor.mem]
    exact (marker_spill entry listed).1
  have addr : s.readReg64 (.gpr 21) + 64#64 = p + 64#64 := by rw [ready.slot]
  obtain ⟨h17, c18⟩ := ready.cursor.loadWordAt (j := 18) entry 9 21 64 (p + 64#64)
    (by decide) (by decide) addr readable rfl rfl
  let tested := writeAt s 9 (s.mem.read64 (p + 64#64)) (sitePC initial.pc 18)
  have compared : tested.readReg .W64 (.gpr 9) = marker := by
    change tested.readReg64 (.gpr 9) = marker
    rw [write_same _ _ _ _ (by decide), ready.cursor.mem]
    exact (marker_spill entry listed).2
  by_cases empty : marker = 0#64
  · have inactive : occupied initial.mem p = false := by
      change (marker != 0#64) = false
      simp [empty]
    have test : (tested.readReg .W64 (.gpr 9) == 0#64) = true := by rw [compared, empty]; rfl
    obtain ⟨h18, c31⟩ := c18.cbzAt (j := 31) entry .W64 9 52 true rfl test rfl
    refine ⟨tested.setPC (sitePC initial.pc 31), ?_, ?_⟩
    · simpa [probeTrace, qualifies_eq, p, inactive, event] using (cursor_single_classified entry ready.cursor h17).append (cursor_single_classified entry c18 h18)
    · simp only [qualifies_eq, ← show p = slotAddress (table initial) i from rfl, inactive, Bool.false_and,
        Bool.false_eq_true, if_false]
      exact ⟨c31, ready.needle, ready.endpoint, ready.slot, ready.count⟩
  · have active : occupied initial.mem p = true := by
      change (marker != 0#64) = true
      simp [empty]
    have test : (tested.readReg .W64 (.gpr 9) == 0#64) = false := by
      rw [compared]
      exact beq_eq_false_iff_ne.mpr empty
    obtain ⟨h18, c19⟩ := c18.cbzAt (j := 19) entry .W64 9 52 false rfl test rfl
    have start : LoopState initial (tested.setPC (sitePC initial.pc 19)) 19 i n :=
      ⟨c19, ready.needle, ready.endpoint, ready.slot, ready.count⟩
    obtain ⟨u, checked, position⟩ := classified_compare_identifier callee entry listed active start
    cases matched : fieldMatches initial i false
    · have no : qualifies (request initial) (endpointBytes initial) (slotData initial i) = false := by
        rw [qualifies_eq, matched]
        simp
      refine ⟨u, ?_, ?_⟩
      · simpa [probeTrace, p, active, matched, no, event, List.append_assoc] using ((cursor_single_classified entry ready.cursor h17).append (cursor_single_classified entry c18 h18)).append checked
      · simpa [no, matched] using position
    · have yes : qualifies (request initial) (endpointBytes initial) (slotData initial i) =
          fieldMatches initial i true := by
        rw [qualifies_eq, matched]
        change (occupied initial.mem p && true && _) = _
        rw [active]
        rfl
      have now : LoopState initial u 24 i n := by simpa [matched] using position
      obtain ⟨v, closed, result⟩ := classified_compare_endpoint callee entry listed active now
      refine ⟨v, ?_, ?_⟩
      · simpa [probeTrace, p, active, matched, yes, event, List.append_assoc] using
          ((cursor_single_classified entry ready.cursor h17).append (cursor_single_classified entry c18 h18)).append (checked.append closed)
      · simpa [yes] using result


private theorem sub_exact (a b : Address) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

private def decrementState (base : Address) (s : State) : State :=
  let counter := s.readReg64 (.gpr 22)
  (writeAt s 22 (counter - 1#64) (sitePC base 33)).setPState (AddWithCarry64 counter (~~~1#64) true).2

private theorem decrementAt {initial s : State} (entry : Entry initial) (cursor : Cursor initial 32 s) :
    FindClassified initial.pc (returnPC initial) s [event initial.pc 32] (decrementState initial.pc s) ∧
      Cursor initial 33 (decrementState initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[32]! s = decrementState initial.pc s := by
    change ((s.writeReg64 (.gpr 22) (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).2).advancePC = _
    rw [sub_exact]
    change ((s.writeReg64 (.gpr 22) (s.readReg64 (.gpr 22) - 1#64)).setPState _).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ 32 33 4#64 rfl]
    rfl
  have observe_pc : observe s instructions[32]! = event initial.pc 32 :=
    congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc
  have writeFrame := core_write s 22 (s.readReg64 (.gpr 22) - 1#64) (sitePC initial.pc 33) (by decide)
  refine ⟨cursor_single_classified entry cursor (cursor.instruction entry effect observe_pc), rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans ?_⟩
  exact ⟨writeFrame.ambient, writeFrame.registers⟩

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 112#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 112#64 = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add,
    Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem advanceScan {initial s : State} (entry : Entry initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState initial s 31 index (remaining + 1)) :
    ∃ t, FindClassified initial.pc (returnPC initial) s
      [event initial.pc 31, event initial.pc 32, event initial.pc 33] t ∧
      LoopState initial t (if remaining = 0 then 34 else 17) (index + 1) remaining := by
  obtain ⟨h21, c22⟩ := ready.cursor.addAt (j := 32) entry 21 21 112 (by decide) (by decide) rfl rfl
  obtain ⟨h22, c23⟩ := decrementAt entry c22
  let added := writeAt s 21 (s.readReg64 (.gpr 21) + 112#64) (sitePC initial.pc 32)
  let dropped := decrementState initial.pc added
  have stored : dropped.readReg64 (.gpr 22) = BitVec.ofNat 64 remaining := by
    change (writeAt added 22 (added.readReg64 (.gpr 22) - 1#64) (sitePC initial.pc 33)).readReg64 (.gpr 22) = _
    rw [write_same _ _ _ _ (by decide)]
    change s.readReg64 (.gpr 22) - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.readReg64 (.gpr 21) = slotAddress (table initial) (index + 1) := by
    change s.readReg64 (.gpr 21) + 112#64 = _
    rw [ready.slot, shift_slot]
  have zeroFlag : dropped.pstate.z = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    change (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).2.z = _
    rw [Discv5.IPLAN.ARM64.cmp64_eq, ready.count]
  by_cases last : remaining = 0
  · have branch : (!dropped.pstate.z) = false := by rw [zeroFlag, last]; rfl
    obtain ⟨h23, c24⟩ := c23.neAt (j := 34) entry (-64#64) false rfl branch rfl
    exact ⟨_, ((cursor_single_classified entry ready.cursor h21).append h22).append (cursor_single_classified entry c23 h23), by
      rw [if_pos last]
      exact ⟨c24, ready.needle, ready.endpoint, moved, stored⟩⟩
  · have diff (eq : BitVec.ofNat 64 (remaining + 1) = 1#64) : False := by
      have h := congrArg BitVec.toNat eq
      have small : remaining + 1 < 2^64 := by unfold slotCount at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      change remaining + 1 = 1 at h
      exact last (by omega)
    have branch : (!dropped.pstate.z) = true := by
      rw [zeroFlag, beq_eq_false_iff_ne.mpr diff]
      rfl
    obtain ⟨h23, c12⟩ := c23.neAt (j := 17) entry (-64#64) true rfl branch rfl
    exact ⟨_, ((cursor_single_classified entry ready.cursor h21).append h22).append (cursor_single_classified entry c23 h23), by
      rw [if_neg last]
      exact ⟨c12, ready.needle, ready.endpoint, moved, stored⟩⟩

theorem classified_scan {initial : State} (callee : CheckedCompare) (entry : Entry initial) :
    ∀ remaining index s, index + (remaining + 1) ≤ slotCount →
    LoopState initial s 17 index (remaining + 1) →
    ∃ t, FindClassified initial.pc (returnPC initial) s (scanTrace initial index (remaining + 1)) t ∧
      Cursor initial 35 t ∧
      t.readReg64 .x0 = addressResult initial (search (slotData initial) (request initial) (endpointBytes initial) index (remaining + 1)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := classified_probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (endpointBytes initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      obtain ⟨last, exit⟩ := next.cursor.constantAt (j := 35) entry 0 0 (by decide) (by decide) rfl rfl
      refine ⟨_, ?_, exit, ?_⟩
      · have path := first.append (advance.append (cursor_single_classified entry next.cursor last))
        simpa [scanTrace, q, event] using path
      · simp [search, q, addressResult, writeAt]
        rfl
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      have step : FindClassified initial.pc (returnPC initial) s (scanTrace initial index (0 + 1)) mid := by
        simpa only [scanTrace, q, if_pos rfl] using first
      exact ⟨mid, step, result.1, by simpa [search, q, addressResult] using result.2⟩
  | succ remaining ih =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := classified_probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (endpointBytes initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      have nextReady : LoopState initial after 17 (index + 1) (remaining + 1) := by
        simpa only [show ¬remaining + 1 = 0 by omega, if_false] using next
      obtain ⟨t, last, exit, value⟩ := ih (index + 1) after (by omega) nextReady
      refine ⟨t, ?_, exit, ?_⟩
      · have path := first.append (advance.append last)
        simpa [scanTrace, q, List.append_assoc] using path
      · simpa [search, q] using value
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      exact ⟨mid, by simpa only [scanTrace, q, if_pos rfl] using first, result.1,
        by simpa [search, q, addressResult] using result.2⟩


open Discv5.Bucket.ARM64 (saveOrder savedBytes slot slot_second saved_pair loadPair load_offset load_last sp_aligned)
private theorem restore_encoding (n : Nat) (hn : n < 5) :
    instructions[(restoreSite n).val]! =
      .ldp .W64 false (saveOrder (5 - n)).1 (saveOrder (5 - n)).2
        (.Offset .sp (BitVec.ofNat 64 (16 * (5 - n)))) := by
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem restore_advance (base : Address) (n : Nat) (hn : n < 5) :
    sitePC base (restoreSite n) + 4#64 = sitePC base (restoreSite (n + 1)) := by
  apply site_add
  unfold restoreSite
  change BitVec.ofNat 64 (4 * ((35 + n)%42)) + BitVec.ofNat 64 4 =
    BitVec.ofNat 64 (4 * ((35 + (n + 1))%42))
  rw [← BitVec.ofNat_add, Nat.mod_eq_of_lt (by omega : 35 + n < 42),
    Nat.mod_eq_of_lt (by omega : 35 + (n + 1) < 42)]
  congr 1

private theorem core_pair (s : State) (r q : BitVec 5) (v w pc : Address)
    (rScratch : clobbered r = true) (qScratch : clobbered q = true) :
    CoreFrame s (((s.writeReg64 (.gpr r) v).writeReg64 (.gpr q) w).setPC pc) := by
  refine ⟨rfl, ?_⟩
  intro i keep
  have apart (k : BitVec 5) (scratch : clobbered k = true) : i ≠ k := by
    intro same
    subst i
    rw [scratch] at keep
    contradiction
  exact (write_other (s.writeReg64 (.gpr r) v) q i w pc (apart q qScratch)).trans
    (write_other s r i v pc (apart r rScratch))

private theorem restore_core {initial first : State} (n : Nat) (inside : n < 5) :
    CoreFrame (restoreBody initial first n) (restoreBody initial first (n + 1)) := by
  have pair : ∃ a b : BitVec 5, saveOrder (5 - n) = (.gpr a, .gpr b) ∧ clobbered a = true ∧ clobbered b = true := by
    have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl
    · exact ⟨27, 28, rfl, rfl, rfl⟩
    · exact ⟨25, 26, rfl, rfl, rfl⟩
    · exact ⟨23, 24, rfl, rfl, rfl⟩
    · exact ⟨21, 22, rfl, rfl, rfl⟩
    · exact ⟨19, 20, rfl, rfl, rfl⟩
  obtain ⟨a, b, eq, ha, hb⟩ := pair
  rw [restoreBody, eq]
  exact core_pair _ a b _ _ _ ha hb

private theorem restore_step {initial first : State} (entry : Entry initial) (n : Nat) (hn : n < 5)
    (cursor : Cursor initial (restoreSite n) (restoreBody initial first n)) :
    FindClassified initial.pc (returnPC initial) (restoreBody initial first n) [restoreEvent initial n]
      (restoreBody initial first (n + 1)) ∧ Cursor initial (restoreSite (n + 1)) (restoreBody initial first (n + 1)) := by
  let s := restoreBody initial first n
  let k := 5 - n
  have sp : s.sp = (stack initial).base := cursor.sp
  have km : k ≤ 5 := by omega
  have baseAddress : s.sp + BitVec.ofNat 64 (16 * k) = slot (stack initial).base (2 * k) := by
    rw [sp, slot, show 16 * k = 8 * (2 * k) by omega]
  have firstRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k)) 8 = true := by
    rw [cursor.mem, baseAddress]
    exact saved_readable entry 6 (by omega)
  have secondRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8) 8 = true := by
    change s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true
    rw [cursor.mem, baseAddress, slot_second]
    exact saved_readable entry 6 (by omega)
  have aligned : s.spAligned = true :=
    sp_aligned (by rw [sp]; exact stack_aligned entry)
  have effect : (program initial.pc).evalInst instructions[(restoreSite n).val]! s =
      restoreBody initial first (n + 1) := by
    rw [restore_encoding n hn, eval_shared, load_offset _ _ _ _ _ aligned firstRead secondRead]
    unfold loadPair
    rw [cursor.mem, baseAddress]
    change ((s.writeReg64 (saveOrder k).1 ((spilled initial).read64 (slot (stack initial).base (2 * k)))).writeReg64
      (saveOrder k).2 ((spilled initial).read64 (slot (stack initial).base (2 * k) + 8#64))).advancePC = _
    rw [slot_second]
    obtain ⟨a, b⟩ := saved_pair initial 6 (by decide) (k := k) (by omega)
    change (spilled initial).read64 (slot (stack initial).base (2 * k)) = _ at a
    change (spilled initial).read64 (slot (stack initial).base (2 * k + 1)) = _ at b
    rw [a, b]
    have pc : s.pc + 4#64 = sitePC initial.pc (restoreSite (n + 1)) :=
      cursor.pc.symm ▸ restore_advance initial.pc n hn
    change ((s.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1)).writeReg64
      (saveOrder k).2 (initial.readReg64 (saveOrder k).2)).setPC (s.pc + 4#64) = _
    rw [pc]
    rfl
  have obs : observe s instructions[(restoreSite n).val]! = restoreEvent initial n := by
    rw [restore_encoding n hn]
    change (⟨s.pc, some (s.sp + BitVec.ofNat 64 (16 * k), 16), none⟩ : Access) = _
    rw [cursor.pc, baseAddress]
    rfl
  have stays (w : State) (p : Address) :
      (w.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1) |>.writeReg64 (saveOrder k).2
        (initial.readReg64 (saveOrder k).2) |>.setPC p).sp = w.sp ∧
      (w.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1) |>.writeReg64 (saveOrder k).2
        (initial.readReg64 (saveOrder k).2) |>.setPC p).mem = w.mem := by
    have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have stable := stays s (sitePC initial.pc (restoreSite (n + 1)))
  have frame := restore_core (initial := initial) (first := first) n hn
  exact ⟨cursor_single_classified entry cursor (cursor.instruction entry effect obs),
    rfl, frame.live.trans cursor.live, stable.2.trans cursor.mem, stable.1.trans cursor.sp, cursor.frame.trans frame⟩

theorem classified_popBody {initial first : State} (entry : Entry initial) (cursor : Cursor initial 35 first) (n : Nat)
    (within : n ≤ 5) :
    FindClassified initial.pc (returnPC initial) first (restoreTrace initial n) (restoreBody initial first n) ∧
      Cursor initial (restoreSite n) (restoreBody initial first n) := by
  induction n with
  | zero => exact ⟨.done _, cursor⟩
  | succ n ih =>
    obtain ⟨prefixRun, next⟩ := ih (by omega)
    obtain ⟨one, last⟩ := restore_step entry n (by omega) next
    exact ⟨prefixRun.append one, last⟩

private theorem classified_topPair {initial s : State} (entry : Entry initial) (cursor : Cursor initial 40 s) :
    FindClassified initial.pc (returnPC initial) s [⟨sitePC initial.pc 40, some ((stack initial).base, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact stack_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.mem, cursor.sp]
    have grant := saved_readable entry 6 (k := 0) (by decide)
    change (spilled initial).canRead ((stack initial).base + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : s.mem.canRead (s.sp + 8) 8 = true := by
    rw [cursor.mem, cursor.sp]
    exact saved_readable entry 6 (k := 1) (by decide)
  have effect : (program initial.pc).evalInst instructions[40]! s = returnReady initial s := by
    change (program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s = _
    rw [eval_shared, load_last _ _ aligned left right]
    unfold loadPair
    have restoreSP : s.sp + 96#64 = initial.sp := by
      rw [cursor.sp]
      exact BitVec.sub_add_cancel _ _
    have pair := saved_pair initial 6 (by decide) (k := 0) (by decide)
    have a : (spilled initial).read64 (stack initial).base = initial.readReg64 (.gpr 29) := by
      have x := pair.1
      change (spilled initial).read64 ((stack initial).base + 0#64) = _ at x
      simpa only [BitVec.add_zero] using x
    have b : (spilled initial).read64 ((stack initial).base + 8#64) = returnPC initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).advancePC = _
    rw [restoreSP, cursor.mem, cursor.sp, a, b]
    change _ = _
    have pc := site_add initial.pc 40 41 4#64 rfl
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (returnPC initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[40]! = ⟨sitePC initial.pc 40, some ((stack initial).base, 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
  exact cursor_single_classified entry cursor (cursor.instruction entry effect obs)

theorem classified_finish {initial first : State} (entry : Entry initial) (cursor : Cursor initial 35 first) :
    ∃ t, FindClassified initial.pc (returnPC initial) first (finishTrace initial) t ∧ Restored initial t ∧
      t.readReg64 .x0 = first.readReg64 .x0 := by
  obtain ⟨pops, c40⟩ := classified_popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  let t := prepared.setPC (returnPC initial)
  have c40' : Cursor initial 40 mid := c40
  have top := classified_topPair entry c40'
  have loaded : ImageLoaded initial.pc prepared.mem := by
    have memory : prepared.mem = spilled initial := c40'.mem
    rw [memory]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have lr : prepared.readReg64 .lr = returnPC initial := rfl
  have lastStep : (program initial.pc).evalInst instructions[41]! prepared = t := by
    change prepared.setPC (prepared.readReg64 .lr) = _
    rw [lr]
  have last := retire_at entry 41 loaded cursor.live rfl lastStep
  have prepFrame : CoreFrame mid prepared := by
    refine ⟨rfl, ?_⟩
    intro r keep
    have apart (k : BitVec 5) (scratch : clobbered k = true) : r ≠ k := by
      intro same
      subst r
      rw [scratch] at keep
      contradiction
    exact (write_other _ 30 r _ _ (apart 30 rfl)).trans (write_other _ 29 r _ _ (apart 29 rfl))
  refine ⟨t, pops.append (top.append (find_single_classified last 41 loaded rfl)), ⟨rfl, rfl, c40'.mem, cursor.live,
    c40'.frame.trans (prepFrame.trans (core_pc prepared _)), ?_⟩, rfl⟩
  intro i low high
  have n : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
    i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨
    i.toNat = 29 ∨ i.toNat = 30 := by omega
  rcases n with value | value | value | value | value | value | value | value | value | value | value | value
  · have eq : i = 19#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 20#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 21#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 22#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 23#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 24#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 25#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 26#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 27#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 28#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 29#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 30#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl


theorem FindClassified.erase {base stop : Address} {s t : State} {events : List Access}
    (run : FindClassified base stop s events t) : Replay base stop s events t := by
  induction run with
  | done => exact .done _
  | next running inside fetched _ _ ih => exact .next running inside fetched ih

theorem classified_completed {s t : State} {events : List Access}
    (entry : Entry s) (done : Completed s t events) : FindClassified s.pc (returnPC s) s events t := by
  obtain ⟨start, prefixRun, ready⟩ := classified_prepare entry
  have readyCount : LoopState s start 17 0 (255 + 1) := ready
  obtain ⟨before, body, exit, _⟩ := classified_scan _root_.ARM64.discv5_equal.equal entry 255 0 start (by decide) readyCount
  obtain ⟨last, suffix, restored, _⟩ := classified_finish entry exit
  have path := (prefixRun.append body).append suffix
  have unique := done.1.unique (FindClassified.erase path) done.2.1 restored.returnPC
  obtain ⟨rfl,rfl⟩ := unique
  exact path
end Discv5.SessionFind.ARM64

namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
theorem find_call_public_trace_closed {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (15 : Site)) (pb : b.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))))
    (eb : Discv5.SessionFind.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (same : FindPublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) stop)
    :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 ∧ ta.pc = sitePC base (16 : Site) ∧ tb.pc = sitePC base (16 : Site) := by
  obtain ⟨ta,tb,xa,xb,da,db,eq,finish⟩ :=
    find_call_public_trace_classified la lb ra rb pa pb outside ea eb same stopA stopB
  obtain ⟨trace,runA,runB⟩ := finish (Discv5.SessionFind.ARM64.classified_completed ea da) (Discv5.SessionFind.ARM64.classified_completed eb db)
  have apc : ta.pc = sitePC base (16 : Site) := by
    have h := da.2.1
    simpa [Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pa,sitePC,BitVec.add_assoc] using h
  have bpc : tb.pc = sitePC base (16 : Site) := by
    have h := db.2.1
    simpa [Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pb,sitePC,BitVec.add_assoc] using h
  exact ⟨trace,ta,tb,runA,runB,eq,apc,bpc⟩

theorem find_call_public_trace_state_closed {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (15 : Site)) (pb : b.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))))
    (eb : Discv5.SessionFind.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (same : FindPublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) stop)
    :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 ∧ ta.pc = sitePC base (16 : Site) ∧ tb.pc = sitePC base (16 : Site) ∧
      ta.sp = a.sp ∧ tb.sp = b.sp ∧
      (∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 28) →
        ta.readReg64 (.gpr r) = a.readReg64 (.gpr r) ∧ tb.readReg64 (.gpr r) = b.readReg64 (.gpr r)) := by
  obtain ⟨ta,tb,xa,xb,da,db,eq,finish⟩ :=
    find_call_public_trace_classified la lb ra rb pa pb outside ea eb same stopA stopB
  obtain ⟨trace,runA,runB⟩ := finish (Discv5.SessionFind.ARM64.classified_completed ea da) (Discv5.SessionFind.ARM64.classified_completed eb db)
  have apc : ta.pc = sitePC base (16 : Site) := by
    have h := da.2.1
    simpa [Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pa,sitePC,BitVec.add_assoc] using h
  have bpc : tb.pc = sitePC base (16 : Site) := by
    have h := db.2.1
    simpa [Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pb,sitePC,BitVec.add_assoc] using h
  have aframe := find_completed_caller_regs ea da
  have bframe := find_completed_caller_regs eb db
  exact ⟨trace,ta,tb,runA,runB,eq,apc,bpc,aframe.1,bframe.1,
    fun r h => ⟨aframe.2 r h,bframe.2 r h⟩⟩


end Discv5.SessionPut.ARM64
