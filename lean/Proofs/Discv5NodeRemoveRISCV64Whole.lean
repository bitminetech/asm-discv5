import Proofs.Discv5NodeRemoveRISCV64Finish

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Reference.NodeCount (slotAddress slots slotSize resultAddress)
open Discv5.Reference.NodeRemove (scan scan_index promoted promoteStores stores)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.StoreBE.RISCV64 (patchRAM)

set_option maxRecDepth 20000

def expectedTrace (place : Placement) (s : Machine) (i : Nat) : List Observation :=
  let base := pc s
  let root := tableBase (place.mapping s) s
  prefixTrace s ++ (if initialMarker place s = 1#8 then
      scanStartTrace base (scratch s) ++
      scanTrace base root (slotAt (place.mapping (clear place s)) root) (initialBucket place s) 0 slots ++
      finishTrace base (scratch s) ((promoted (inputData place s) i).map (slotAddress root))
    else noAccess base [31])

private theorem stores_mem_eq (place : Placement) (writes : List Discv5.Reference.NodeRemove.Store)
    {a b : Machine} (same : a.mem = b.mem) :
    (writes.foldl (applyStore place) a).mem = (writes.foldl (applyStore place) b).mem := by
  induction writes generalizing a b with
  | nil => exact same
  | cons write rest ih =>
    simp only [List.foldl_cons]
    apply ih
    cases write with
    | byte =>
      unfold applyStore patchRAM
      simp only [same]
    | word =>
      unfold applyStore writeRAM
      simp only [same]

set_option maxHeartbeats 4500000 in
set_option linter.unusedSimpArgs false in
theorem run_call {place : Placement} {s : Machine} {i : Nat} (entry : CallEntry place s i) :
    ∃ t, FramedReplay place (tableRegion place s) (pc s) s (expectedTrace place s i) t ∧
      t.regs.get? .PC = some (link s) ∧
      t.mem = ((stores (inputData place s) (tableBase (place.mapping s) s) i (currentTime place s)).foldl
        (applyStore place) s).mem ∧ Stable place (tableRegion place s) s t := by
  let root := tableBase (place.mapping s) s
  obtain ⟨p, header, start, pm, preg⟩ := prologue entry
  have clearSpec : applyStore place s (.byte (slotAddress (tableBase (place.mapping s) s) i + 104#64) 0) = clear place s := by
    unfold applyStore clear
    rw [entry.selected]
  have mark := initialMarker_eq entry
  have label := initialBucket_eq entry
  by_cases member : initialMarker place s = 1#8
  · rw [if_pos member] at start
    obtain ⟨q, beginScan, firstRound, qm, qreg⟩ := enter_scan entry start preg
    obtain ⟨r, rounds, endRound, rm, rregs⟩ := scan_to_end entry.env 0 slots (by omega) (qm.trans pm)
      firstRound (tableLease entry) qreg
    let best := promoted (inputData place s) i
    have result : best = scan (inputData place s) (initialBucket place s) slots := by
      unfold best promoted
      dsimp only
      rw [label, if_pos (mark ▸ member)]
    have same := (clear_scan_unchanged entry member (initialBucket place s)).trans result.symm
    rw [same] at rregs
    have go := branch24 entry.env endRound _ rregs.selected
    have classified : best = promoted (inputData place s) i := rfl
    cases chosen : best with
    | none =>
      simp only [chosen, resultAddress, if_true] at go
      let t := branchTo (pc s) 24 r (sitePC (pc s) 31)
      have st : Cursor place (tableRegion place s) s (pc s) 31 t := go.2
      obtain ⟨final, lastRun, returned, fm, stable⟩ := finish_return entry st
      have total := header.trans (beginScan.trans (rounds.trans (go.1.trans lastRun)))
      refine ⟨final, ?_, returned, ?_, stable⟩
      · simpa [expectedTrace, member, ← classified, chosen, finishTrace, noAccess, List.append_assoc] using total
      · change final.mem = _
        rw [fm]
        change r.mem = _
        rw [rm]
        simp only [stores, ← classified, chosen, Option.map_none, Option.getD_none, List.foldl_cons,
          List.foldl_nil]
        rw [clearSpec]
    | some j =>
      have within : j < slots := scan_index (result.symm.trans chosen)
      have nz := (tableLease entry).nonzero j within
      simp only [chosen, resultAddress, nz, if_false] at go
      let t := advanced (pc s) 24 r
      have st : Cursor place (tableRegion place s) s (pc s) 25 t := go.2
      have pointer : t.regs.get? .x29 = some (slotAddress root j) := by
        rw [advanced_read _ _ _ _ (by decide) (by decide), rregs.selected, chosen]
        rfl
      obtain ⟨final, lastRun, returned, fm, stable⟩ := promote_finish entry st within pointer
      have total := header.trans (beginScan.trans (rounds.trans (go.1.trans lastRun)))
      refine ⟨final, ?_, returned, ?_, stable⟩
      · simpa [expectedTrace, member, ← classified, chosen, finishTrace, noAccess, List.append_assoc] using total
      · rw [fm]
        simp only [stores, ← classified, chosen, Option.map_some, Option.getD_some, List.foldl_cons]
        rw [clearSpec]
        exact stores_mem_eq place _ rm
  · rw [if_neg member] at start
    obtain ⟨final, lastRun, returned, fm, stable⟩ := finish_return entry start
    refine ⟨final, ?_, returned, ?_, stable⟩
    · simpa only [expectedTrace, if_neg member] using header.trans lastRun
    · rw [fm, pm]
      have absent : promoted (inputData place s) i = none := by
        unfold promoted
        dsimp only
        rw [← mark, if_neg member]
      simp only [stores, absent, Option.map_none, Option.getD_none, List.foldl_cons, List.foldl_nil]
      rw [clearSpec]

end Discv5.Model.NodeRemove.RISCV64
