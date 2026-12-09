import Proofs.Discv5WakeupRISCV64ReadLoans

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def pingAt (p : Placement) (s : Machine) (state : Address) := readWord p s (state + 160#64)
def refreshAt (p : Placement) (s : Machine) (state : Address) := readWord p s (state + 168#64)
def nextDeadline (p : Placement) (s : Machine) (state : Address) :=
  Discv5.Wakeup.earliest (pingAt p s state) (refreshAt p s state) (requestsAt p s (state + 233136#64) 32)

def computeTrace (p : Placement) (s : Machine) (base scratchAddr state : Address) :=
  [event base 6 (scratchAddr + 8#64), event base 7 (state + 160#64), event base 8 (state + 168#64)] ++
  refreshTrace base (refreshAt p s state) ++ [event base 15, event base 16, event base 17, event base 18] ++
  scanTrace p s base (state + 233136#64) 32

theorem compute_deadline {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 6 s)
    (haveScratch : Gpr.read s .s10 = some (scratch initial))
    (stateValue : readWord p s (scratch initial + 8#64) = statePointer p initial) :
    ∃ t, Replay base (link initial) s (computeTrace p s base (scratch initial) (statePointer p initial)) t ∧
      Cursor p initial base 30 t ∧ Gpr.read t .s0 = some (nextDeadline p s (statePointer p initial)) ∧
      Gpr.read t .s10 = some (scratch initial) ∧ Gpr.read t .sp = Gpr.read s .sp ∧ t.mem = s.mem ∧
      Gpr.read t .s1 = some (statePointer p initial) := by
  let state := statePointer p initial
  let ping := pingAt p s state
  let refresh := refreshAt p s state
  have desc := descriptor_span entry
  have pspan := timer_word_span entry 160 (by decide)
  have rspan := timer_word_span entry 168 (by decide)
  have pa := timer_word_aligned entry 160 (by decide) (by decide)
  have ra := timer_word_aligned entry 168 (by decide) (by decide)
  obtain ⟨a, reads, at9, aState, aPing, aRefresh, aMem, aKept⟩ :=
    read_initial entry cursor (scratch initial) state haveScratch stateValue desc entry.descriptorAligned pspan pa rspan ra
  obtain ⟨b, refreshRun, at15, bTime, bMem, bKept⟩ := choose_refresh entry at9 ping refresh aPing aRefresh
  have bState : Gpr.read b .s1 = some state := (bKept .s1 (by decide) (by decide) (by decide)).trans aState
  obtain ⟨c, setup, at19, cPtr, cCount, cTime, cMem, cKept⟩ := scan_entry entry at15 state (chooseInitial ping refresh) bState bTime
  have scanMemory : c.mem = s.mem := cMem.trans (bMem.trans aMem)
  obtain ⟨t, scan, finish, result, tMem, tKept⟩ := scan_slots 32 (by decide) entry at19
    (state + 233136#64) (chooseInitial ping refresh) cPtr cTime cCount (all_requests_readable entry)
  have scratchA : Gpr.read a .s10 = some (scratch initial) :=
    (aKept .s10 (by decide) (by decide) (by decide)).trans haveScratch
  have scratchB : Gpr.read b .s10 = some (scratch initial) :=
    (bKept .s10 (by decide) (by decide) (by decide)).trans scratchA
  have scratchC : Gpr.read c .s10 = some (scratch initial) :=
    (cKept .s10 (by decide) (by decide) (by decide)).trans scratchB
  refine ⟨t, ?_, finish, ?_, (tKept .s10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans scratchC,
    ?_, tMem.trans scanMemory, ?_⟩
  · rw [scanTrace_same scanMemory] at scan
    simpa [computeTrace, List.append_assoc, state, refresh] using
      reads.append (refreshRun.append (setup.append scan))
  · rw [scanResult_same scanMemory, scan_reference] at result
    rw [← choose_reference] at result
    simpa [nextDeadline, ping, refresh, state] using result

  · exact (tKept .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((cKept .sp (by decide) (by decide) (by decide)).trans
        ((bKept .sp (by decide) (by decide) (by decide)).trans (aKept .sp (by decide) (by decide) (by decide))))



  · exact (tKept .s1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((cKept .s1 (by decide) (by decide) (by decide)).trans bState)


def preparedState (p : Placement) (base : Address) (s : Machine) (values : SavedValues s) : Machine :=
  writeAdvance base 5 (prologueState p base s values) .s10 (scratch s) (sitePC base 6)

theorem compute_from_entry {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) :
    let ready := preparedState p base s values
    ∃ t, Replay base (link s) s
      (prologueTrace base s ++ [event base 5] ++ computeTrace p ready base (scratch s) (statePointer p s)) t ∧
      Cursor p s base 30 t ∧ Gpr.read t .s0 = some (nextDeadline p ready (statePointer p s)) ∧
      Gpr.read t .s10 = some (scratch s) ∧ Gpr.read t .sp = some (Discv5.Bucket.RISCV64.stack s).base ∧ t.mem = ready.mem ∧
      Gpr.read t .s1 = some (statePointer p s) := by
  obtain ⟨prepare, cursor, scratchReg⟩ := prepare_scratch entry values
  let ready := preparedState p base s values
  have memory : ready.mem = (prologueState p base s values).mem := advance_mem _ _ _ _ _ _
  have stateWord : readWord p ready (scratch s + 8#64) = statePointer p s := by
    have same : readWord p ready (scratch s + 8#64) = readWord p (prologueState p base s values) (scratch s + 8#64) := by
      simp [readWord, Discv5.Action.RISCV64.readWord, same_view memory]
    rw [same, prologue_timer_word entry values (.inl (descriptor_span entry))]
    rfl
  obtain ⟨t, run, done, value, scratchReg', stackReg, mem, stateReg⟩ := compute_deadline entry cursor scratchReg stateWord
  have readySP : Gpr.read ready .sp = some (Discv5.Bucket.RISCV64.stack s).base := by
    exact (Gpr.read_other _ _ _ _ _ _ _ (by decide)).trans (prologue_sp values)
  exact ⟨t, by simpa [List.append_assoc] using prepare.append run, done, value, scratchReg', stackReg.trans readySP, mem, stateReg⟩

end Discv5.Wakeup.RISCV64
