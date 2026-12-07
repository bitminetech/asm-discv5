import Proofs.Discv5NodeRemoveARM64Layout

namespace Discv5.Model.NodeRemove.ARM64
set_option maxRecDepth 4000
open Arm64 Discv5.Baseline
open Discv5.Reference.NodeCount (slotAddress slots slotSize resultAddress)
open Discv5.Reference.NodeRemove (scan scan_index promoted stores promoteStores)

theorem clear_scratch {s : State} {i : Nat} (entry : CallEntry s i)
    {off : Nat} (fits : off + 8 ≤ 32) :
    (clear s).read64 (scratch s + BitVec.ofNat 64 off) =
      s.mem.read64 (scratch s + BitVec.ofNat 64 off) := by
  apply write8_read64_other
  intro j hj
  apply separate entry.scratchTable (scratchByte entry.scratchValid (by omega))
  rw [entry.selected]
  exact slotInside entry.tableValid entry.inside (by decide)

theorem CallEntry.promotionLayout {s : State} {i j : Nat} (entry : CallEntry s i)
    (inside : j < slots) : PromotionLayout s.pc (scratch s) (slotAddress (tableBase s) j) := by
  constructor
  · intro site q hq k hk
    exact separate entry.codeTable (codeByte entry.codeValid site hq)
      (slotInside entry.tableValid inside (by unfold slotSize; omega))
  · intro q hq k hk
    exact separate entry.scratchTable (scratchByte entry.scratchValid (off := 24) (by omega))
      (slotInside entry.tableValid inside (by unfold slotSize; omega))

theorem clear_canRead (s : State) (p : Address) (size : Nat) (grant : s.mem.canRead p size = true) :
    (clear s).canRead p size = true :=
  write8_canRead s.mem _ p _ size grant

theorem CallEntry.afterClear {s : State} {i : Nat} (entry : CallEntry s i) :
    TableLease (clear s) (tableBase s) where
  marker j inside := clear_canRead s _ _ (entry.markerRead j inside)
  bucket j inside := clear_canRead s _ _ (entry.bucketRead j inside)
  added j inside := clear_canRead s _ _ (entry.addedRead j inside)
  nonzero _ inside := slot_nonzero entry.tableValid entry.tableNonzero inside

theorem CallEntry.writableAfterClear {s : State} {i j : Nat} (entry : CallEntry s i)
    (inside : j < slots) : PromotionGrants (clear s) (slotAddress (tableBase s) j) := by
  obtain ⟨marker, live, fails, check⟩ := entry.write j inside
  constructor <;> simp only [clear, write8_canWrite] <;> assumption

theorem CallEntry.loadedAfterClear {s : State} {i : Nat} (entry : CallEntry s i) :
    ImageLoaded s.pc (clear s) := by
  apply write8_loaded entry.start.loaded
  intro site j within
  apply separate entry.codeTable (codeByte entry.codeValid site within)
  rw [entry.selected]
  exact slotInside entry.tableValid entry.inside (by decide)

def expectedTrace (s : State) (index : Nat) : List Observation :=
  prefixTrace s.pc s ++
    (if initialMarker s = 1#8 then
      scanStartTrace s.pc s ++
      scanTrace s.pc (tableBase s) (slotAt (clear s) (tableBase s)) (initialBucket s) 0 slots ++
      finishTrace s.pc (scratch s) ((promoted (inputData s) index).map (slotAddress (tableBase s)))
     else noAccess s.pc [31])

theorem initialMarker_eq {s : State} {i : Nat} (entry : CallEntry s i) :
    initialMarker s = (inputData s i).marker := by
  change s.mem.read8 (removed s + 104#64) = s.mem.read8 (slotAddress (tableBase s) i + 104#64)
  rw [entry.selected]

theorem initialBucket_eq {s : State} {i : Nat} (entry : CallEntry s i) :
    initialBucket s = (inputData s i).bucket := by
  change s.mem.read8 (removed s + 105#64) = s.mem.read8 (slotAddress (tableBase s) i + 105#64)
  rw [entry.selected]

set_option maxHeartbeats 4000000 in
theorem run_call {s : State} {i : Nat} (entry : CallEntry s i) :
    ∃ final, FramedReplay s.pc s (expectedTrace s i) final ∧
      final.pc = link s ∧
      final.mem = (stores (inputData s) (tableBase s) i (currentTime s)).foldl applyStore s.mem := by
  have marker := initialMarker_eq entry
  have bucket := initialBucket_eq entry
  have markerRead : s.mem.canRead (removed s + 104#64) 1 = true := by
    rw [entry.selected]
    exact entry.markerRead i entry.inside
  have bucketRead : s.mem.canRead (removed s + 105#64) 1 = true := by
    rw [entry.selected]
    exact entry.bucketRead i entry.inside
  have clearPermit : s.mem.canWrite (removed s + 104#64) 1 = true := by
    rw [entry.selected]
    exact (entry.write i entry.inside).marker
  obtain ⟨p, head, afterHead, pm, preg⟩ :=
    prologue entry.start markerRead bucketRead clearPermit entry.loadedAfterClear
  have ps : scratch p = scratch s := head.kept.scratch_same
  have clearSpec : applyStore s.mem (.byte (slotAddress (tableBase s) i + 104#64) 0) = clear s := by
    unfold applyStore clear
    rw [entry.selected]
  by_cases member : initialMarker s = 1#8
  · rw [if_pos member] at afterHead
    have stateReadable : p.mem.canRead (scratch p + 8#64) 8 = true := by
      rw [ps, pm]
      exact clear_canRead s _ _ entry.stateRead
    have tableSame : tableBase p = tableBase s := by
      unfold tableBase
      rw [ps, pm, clear_scratch entry (off := 8) (by decide)]
    obtain ⟨q, beginScan, scanStart, qm, qreg⟩ := enter_scan afterHead stateReadable tableSame preg
    obtain ⟨r, rounds, tailStart, rm, rregs⟩ :=
      scan_to_end 0 slots (by omega) scanStart (qm.trans pm) entry.afterClear qreg
    let selected := promoted (inputData s) i
    have selected_before : selected = scan (inputData s) (initialBucket s) slots := by
      unfold selected promoted
      rw [bucket, if_pos (marker ▸ member)]
    have selected_after :
        scan (slotAt (clear s) (tableBase s)) (initialBucket s) slots = selected :=
      (clear_scan_unchanged entry.tableValid entry.inside entry.selected member _).trans
        selected_before.symm
    rw [selected_after] at rregs
    have rs : scratch r = scratch s :=
      (rounds.kept.scratch_same.trans beginScan.kept.scratch_same).trans ps
    have rl : link r = link s :=
      (head.trans (beginScan.trans rounds)).kept.link_same
    have tailBranch := site24 tailStart
    have classified : selected = promoted (inputData s) i := rfl
    cases chosen : selected with
    | none =>
      have choose : r.readReg64 (.gpr 12) = 0 := by
        rw [rregs.selected, chosen]
        rfl
      simp only [choose, beq_self_eq_true, if_true] at tailBranch
      have finish := site31 tailBranch.2
      have total := head.trans (beginScan.trans (rounds.trans (tailBranch.1.trans finish)))
      refine ⟨(r.setPC (sitePC s.pc 31)).setPC (link r), ?_, rl, ?_⟩
      · simpa only [expectedTrace, member, if_true, ps, ← classified, chosen,
          scanStartTrace, finishTrace, Option.map_none, noAccess, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_assoc] using total
      · change r.mem = _
        rw [rm]
        simp only [stores, ← classified, chosen, Option.map_none, Option.getD_none, List.foldl_cons,
          List.foldl_nil, clearSpec]
    | some j =>
      have inside : j < slots := scan_index (selected_before.symm.trans chosen)
      have sel : r.readReg64 (.gpr 12) = slotAddress (tableBase s) j := by
        rw [rregs.selected, chosen]
        rfl
      have nz : slotAddress (tableBase s) j ≠ 0 := entry.afterClear.nonzero j inside
      have test : (r.readReg64 (.gpr 12) == 0) = false := by
        rw [sel]
        exact beq_false_of_ne nz
      simp only [test, Bool.false_eq_true, if_false] at tailBranch
      let u := r.setPC (sitePC s.pc 25)
      have ustart : Cursor s.pc 25 u := tailBranch.2
      have us : scratch u = scratch s := rs
      have um : u.mem = clear s := rm
      have now : currentTime u = currentTime s := by
        unfold currentTime
        rw [us, um, clear_scratch entry (off := 24) (by decide)]
      have ul : link u = link s := rl
      have readable : u.mem.canRead (scratch u + 24#64) 8 = true := by
        rw [um, us]
        exact clear_canRead s _ _ entry.nowRead
      obtain ⟨final, finish, finishPC, finishMem⟩ :=
        promote_finish ustart (by exact sel) readable (um.symm ▸ entry.writableAfterClear inside)
          (us.symm ▸ entry.promotionLayout inside)
      have total := head.trans (beginScan.trans (rounds.trans (tailBranch.1.trans finish)))
      refine ⟨final, ?_, finishPC.trans ul, ?_⟩
      · simpa only [expectedTrace, member, if_true, ps, us, ← classified, chosen,
          scanStartTrace, finishTrace, Option.map_some, noAccess, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append,
          List.tail_cons, List.append_assoc] using total
      · rw [finishMem, um, now]
        simp only [stores, ← classified, chosen, Option.map_some, Option.getD_some, List.foldl_cons, clearSpec]
  · rw [if_neg member] at afterHead
    have tailReplay := site31 afterHead
    have total := head.trans tailReplay
    refine ⟨p.setPC (link p), ?_, head.kept.link_same, ?_⟩
    · simpa only [expectedTrace, member, if_false, noAccess] using total
    · have noPromotion : promoted (inputData s) i = none := by
        unfold promoted
        dsimp only
        rw [← marker, if_neg member]
      change p.mem = _
      rw [pm]
      simp only [stores, noPromotion, Option.map_none, Option.getD_none, List.foldl_cons,
        List.foldl_nil, clearSpec]

end Discv5.Model.NodeRemove.ARM64
