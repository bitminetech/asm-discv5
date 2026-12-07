import Proofs.Discv5NodeRemoveX86_64Finish
import Proofs.Discv5NodeRemoveX86_64Trace

namespace Discv5.Model.NodeRemove.X86_64
open X86 Discv5.Baseline
open Discv5.Reference.NodeCount (slotAddress slots slotSize resultAddress)
open Discv5.Reference.NodeRemove (scan scan_index promoted stores promoteStores)
open Discv5.Model.NodeRemove.ARM64 (separate slotInside slot_nonzero)

set_option maxRecDepth 8000

theorem tableByte {s : Cpu} {i : Nat} (entry : CallEntry s i) {k off j : Nat} (inside : k < slots)
    (within : off + j < slotSize) :
    (tableExtent (tableBase s)).Contains
      (slotAddress (tableBase s) k + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slotInside entry.tableValid inside within

theorem scratchByte {s : Cpu} {i : Nat} (entry : CallEntry s i) {off j : Nat} (within : off + j < 32) :
    (scratchExtent s).Contains (scratch s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact regionByte _ entry.scratchValid within

theorem storeSeparate {s : Cpu} {i j off size : Nat} (entry : CallEntry s i)
    (inside : j < slots) (width : off + size ≤ slotSize) :
    StoreSeparate s.rip (slotAddress (tableBase s) j + BitVec.ofNat 64 off) size := by
  intro site k hk j hj
  exact (separate entry.codeTable (codeByte entry.codeValid site hk)
    (tableByte entry inside (by omega))).symm

theorem promotionLayout {s : Cpu} {i j : Nat} (entry : CallEntry s i) (inside : j < slots) :
    PromotionLayout s.rip (scratch s) s.regs.rsp (slotAddress (tableBase s) j) := by
  refine ⟨storeSeparate entry inside (off := 104) (by decide),
    storeSeparate entry inside (off := 106) (by decide),
    storeSeparate entry inside (off := 107) (by decide),
    storeSeparate entry inside (off := 128) (by decide), ?_, ?_⟩
  · intro j hj offset h
    exact separate entry.scratchTable (scratchByte entry (off := 24) (by omega))
      (slotInside entry.tableValid inside (by unfold slotSize; omega))
  · intro j hj offset h
    exact separate entry.stackTable (regionByte _ entry.stackValid hj)
      (slotInside entry.tableValid inside (by unfold slotSize; omega))

theorem clear_scratch {s : Cpu} {i off : Nat} (entry : CallEntry s i) (within : off + 8 ≤ 32) :
    (clear s).readSize .q (scratch s + BitVec.ofNat 64 off) =
      s.mem.readSize .q (scratch s + BitVec.ofNat 64 off) := by
  apply readWord_writeByte_outside
  intro j hj
  rw [entry.selected]
  exact separate entry.scratchTable (scratchByte entry (by omega))
    (slotInside entry.tableValid entry.inside (by decide))

theorem clear_stack {s : Cpu} {i : Nat} (entry : CallEntry s i) :
    (clear s).readSize .q s.regs.rsp = continuation s := by
  apply readWord_writeByte_outside
  intro j hj
  rw [entry.selected]
  exact separate entry.stackTable (regionByte _ entry.stackValid hj)
    (slotInside entry.tableValid entry.inside (by decide))

theorem initialMarker_eq {s : Cpu} {i : Nat} (entry : CallEntry s i) :
    initialMarker s = (inputData s i).marker := by
  change s.mem.read (removed s + 104#64) = s.mem.read (slotAddress (tableBase s) i + 104#64)
  rw [entry.selected]

theorem initialBucket_eq {s : Cpu} {i : Nat} (entry : CallEntry s i) :
    initialBucket s = (inputData s i).bucket := by
  change s.mem.read (removed s + 105#64) = s.mem.read (slotAddress (tableBase s) i + 105#64)
  rw [entry.selected]

def expectedTrace (s : Cpu) (index : Nat) : List Observation :=
  prefixTrace s.rip s ++
    (if initialMarker s = 1#8 then
      scanStartTrace s.rip s ++
      scanTrace s.rip (tableBase s) (slotAt (clear s) (tableBase s)) (initialBucket s) 0 slots ++
      finishTrace s.rip (scratch s) s.regs.rsp
        ((promoted (inputData s) index).map (slotAddress (tableBase s)))
     else [(sitePC s.rip 30, some (.returnWord s.regs.rsp))])

set_option maxHeartbeats 4000000 in
theorem run_call {s : Cpu} {i : Nat} (entry : CallEntry s i) :
    ∃ t, FramedReplay s.rip s (expectedTrace s i) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.mem = (stores (inputData s) (tableBase s) i (currentTime s)).foldl applyStore s.mem := by
  have startSeparate : StoreSeparate s.rip (removed s + 104#64) 1 := by
    rw [entry.selected]
    exact storeSeparate entry entry.inside (off := 104) (by decide)
  obtain ⟨p, header, start, pm, reg, psp⟩ := prologue entry.start entry.canonicalSites startSeparate
  have ps := header.kept.scratch_same
  have marker := initialMarker_eq entry
  have bucket := initialBucket_eq entry
  have clearSpec : applyStore s.mem (.byte (slotAddress (tableBase s) i + 104#64) 0) = clear s := by
    unfold applyStore clear
    rw [entry.selected]
  by_cases member : initialMarker s = 1#8
  · rw [if_pos member] at start
    have tableSame : tableBase p = tableBase s := by
      change p.mem.readSize .q (scratch p + 8#64) + 2096 = _
      rw [ps, pm, clear_scratch entry (off := 8) (by decide)]
      rfl
    obtain ⟨q, startRun, firstRound, qm, qsp, qreg⟩ := enter_scan start tableSame reg
    have nonzero : ∀ j < slots, slotAddress (tableBase s) j ≠ 0#64 :=
      fun _ => slot_nonzero entry.tableValid entry.tableNonzero
    obtain ⟨r, rounds, endRound, rm, rr⟩ := scan_to_end 0 slots (by omega) firstRound
      (qm.trans pm) entry.canonicalSites nonzero qreg
    have rsp : r.regs.rsp = s.regs.rsp :=
      (rounds.stack_unchanged (scanTrace_no_return _ _ _ _ 0 slots (by simp))).trans (qsp.trans psp)
    have rs : scratch r = scratch s := (rounds.kept.scratch_same.trans startRun.kept.scratch_same).trans ps
    let selected := promoted (inputData s) i
    have selected_before : selected = scan (inputData s) (initialBucket s) slots := by
      unfold selected promoted
      dsimp only
      rw [bucket, if_pos (marker ▸ member)]
    have selected_after := (clear_scan_unchanged entry.tableValid entry.inside entry.selected member
      (initialBucket s)).trans selected_before.symm
    rw [selected_after] at rr
    let a := retire 23 r
    have ea := site23 r endRound.live
    have p23 := endRound.readOrCompute (next := 24) (width := 3) ea.1 rfl (expected := none) rfl
    let b := retire 24 a
    have p24 := branch24 p23.2 entry.canonicalSites
    change FramedReplay s.rip a [(sitePC s.rip 24, none)] b ∧
      Cursor s.rip (if Cc.e.eval a.flags then 30 else 25) b ∧ b.regs = a.regs ∧ b.mem = a.mem at p24
    have decision : a.flags.zf = decide (resultAddress (tableBase s) selected = 0#64) := by
      rw [ea.2, rr.selected]
    have bm : b.mem = clear s := p24.2.2.2.trans (ea.1.memory.trans rm)
    have bsp : b.regs.rsp = s.regs.rsp := by
      rw [p24.2.2.1, ea.1.registers]
      exact rsp
    have bs : scratch b = scratch s := (p23.1.trans p24.1).kept.scratch_same.trans rs
    have bl : continuation b = continuation s := by
      unfold continuation
      rw [bm, bsp, clear_stack entry]
      rfl
    have sameNow : currentTime b = currentTime s := by
      unfold currentTime
      rw [bm, bs, clear_scratch entry (off := 24) (by decide)]
    have classified : selected = promoted (inputData s) i := rfl
    cases chosen : selected with
    | none =>
      simp only [Cc.eval, decision, chosen, resultAddress] at p24
      obtain ⟨lastRun, returned, finalSP, finalMem⟩ :=
        return_at p24.2.1 (bl.symm ▸ entry.returnSafe)
      have total := header.trans (startRun.trans (rounds.trans (p23.1.trans (p24.1.trans lastRun))))
      refine ⟨retire 30 b, ?_, returned.trans bl, finalSP.trans (congrArg (· + 8#64) bsp), ?_⟩
      · simpa [expectedTrace, member, scanStartTrace, finishTrace, noAccess, ps, bsp,
          ← classified, chosen, List.append_assoc] using total
      · rw [finalMem, bm]
        simp only [stores, ← classified, chosen, Option.map_none, Option.getD_none,
          List.foldl_cons, List.foldl_nil, clearSpec]
    | some j =>
      have inside : j < slots := scan_index (selected_before.symm.trans chosen)
      have nz := nonzero j inside
      simp only [Cc.eval, decision, chosen, resultAddress, nz, decide_false, Bool.false_eq_true, if_false] at p24
      have winner : b.regs.r10 = slotAddress (tableBase s) j := by
        rw [p24.2.2.1, ea.1.registers, rr.selected, chosen]
        rfl
      obtain ⟨t, tailRun, returned, finalSP, finalMem⟩ := promote_finish p24.2.1 winner
        (bs.symm ▸ bsp.symm ▸ promotionLayout entry inside) (bl.symm ▸ entry.returnSafe)
      have total := header.trans (startRun.trans (rounds.trans (p23.1.trans (p24.1.trans tailRun))))
      refine ⟨t, ?_, returned.trans bl, finalSP.trans (congrArg (· + 8#64) bsp), ?_⟩
      · simpa [expectedTrace, member, scanStartTrace, finishTrace, noAccess, ps, bs, bsp,
          ← classified, chosen, List.append_assoc] using total
      · rw [finalMem, sameNow, bm]
        simp only [stores, ← classified, chosen, Option.map_some, Option.getD_some, List.foldl_cons, clearSpec]
  · rw [if_neg member] at start
    have pl : continuation p = continuation s := by
      unfold continuation
      rw [pm, psp, clear_stack entry]
      rfl
    obtain ⟨ret, returned, finalSP, finalMem⟩ := return_at start (pl.symm ▸ entry.returnSafe)
    refine ⟨retire 30 p, ?_, returned.trans pl, finalSP.trans (congrArg (· + 8#64) psp), ?_⟩
    · simpa only [expectedTrace, member, if_false, psp] using header.trans ret
    · rw [finalMem, pm]
      have noPromotion : promoted (inputData s) i = none := by
        unfold promoted
        dsimp only
        rw [← marker, if_neg member]
      simp only [stores, noPromotion, Option.map_none, Option.getD_none, List.foldl_cons,
        List.foldl_nil, clearSpec]

end Discv5.Model.NodeRemove.X86_64
