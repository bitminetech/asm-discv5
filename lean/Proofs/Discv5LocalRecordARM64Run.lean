import Proofs.Discv5LocalRecordARM64Result

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access setupTrace pushed)

set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

def entryTrace (s : State) : List Access :=
  setupTrace s ++ initialTrace s ++ [event s.pc 12, event s.pc 13]

def compareTrace (s : State) : List Access :=
  if bufferSize s < headerSize then [] else [event s.pc 14, event s.pc 15]

def capacityTrace (s : State) : List Access := entryTrace s ++ compareTrace s

def shortReturn (s : State) : State :=
  if bufferSize s < headerSize then (checkedHeader s).setPC (sitePC s.pc 24)
  else (checkedLength s).setPC (sitePC s.pc 24)

theorem before_capacity {s : State} (entry : Entry s) :
    let i : Site := if bufferSize s < headerSize then 24 else 14
    Replay s.pc (retPC s) s (entryTrace s) ((checkedHeader s).setPC (sitePC s.pc i)) ∧
      Cursor s i ((checkedHeader s).setPC (sitePC s.pc i)) := by
  obtain ⟨reads, c12⟩ := initial_reads entry
  obtain ⟨comparison, c13⟩ := check_header entry c12
  obtain ⟨decision, next⟩ := skip_header entry c13
  exact ⟨((setup entry).append reads).append (comparison.append decision), next⟩

theorem enough_capacity {s : State} (entry : Entry s) (fits : Fits s) :
    Replay s.pc (retPC s) s (capacityTrace s) (startsRecord s) ∧ Cursor s 16 (startsRecord s) := by
  have h : headerSize + originSize s ≤ bufferSize s := fits
  have header : headerSize ≤ bufferSize s := by omega
  have before := before_capacity entry
  simp only [if_neg (Nat.not_lt.mpr header)] at before
  obtain ⟨comparison, c15⟩ := check_length entry before.2
  have after := skip_length entry c15 header
  simp only [if_pos fits] at after
  unfold capacityTrace compareTrace
  rw [if_neg (Nat.not_lt.mpr header)]
  exact ⟨before.1.append (comparison.append after.1), after.2⟩

theorem short_capacity {s : State} (entry : Entry s) (fits : ¬Fits s) :
    Replay s.pc (retPC s) s (capacityTrace s) (shortReturn s) ∧ Cursor s 24 (shortReturn s) := by
  have before := before_capacity entry
  unfold capacityTrace compareTrace shortReturn
  by_cases short : bufferSize s < headerSize
  · simp only [if_pos short, List.append_nil] at before ⊢
    exact before
  · simp only [if_neg short] at before ⊢
    obtain ⟨compared, c15⟩ := check_length entry before.2
    have declined := skip_length entry c15 (Nat.le_of_not_gt short)
    simp only [if_neg fits] at declined
    exact ⟨before.1.append (compared.append declined.1), declined.2⟩

theorem short_state (s : State) :
    (shortReturn s).mem = spilled s ∧ (shortReturn s).sp = (stack s).base ∧
      (shortReturn s).readReg64 .x0 = 1 ∧ (shortReturn s).tpidrEl0 = s.tpidrEl0 ∧
        (shortReturn s).symtab = s.symtab := by
  by_cases short : bufferSize s < headerSize <;> simp only [shortReturn, short, if_true, if_false] <;>
    simp only [checkedLength, checkedHeader, sizeLoaded, lengthLoaded, failureCode, bufferSaved,
      stateSaved, writeNext, State.setPC, State.setPState, State.advancePC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, pushed,
      Discv5.Bucket.ARM64.stack, State.setMem, spilled, stack, and_self, true_and]
  all_goals exact ⟨rfl, trivial⟩

def beforeCopyTrace (s : State) : List Access := capacityTrace s ++ payloadTrace s ++ [event s.pc 22]

def afterCopyTrace (s : State) : List Access := event s.pc 23 :: finishTrace s

def shortTrace (s : State) : Transcript := ⟨capacityTrace s ++ finishTrace s, [], []⟩

def successTrace (s : State) (copy : List Discv5.Copy.ARM64.Observation) : Transcript :=
  ⟨beforeCopyTrace s, copy, afterCopyTrace s⟩

theorem go_to_copy {s : State} (entry : Entry s) (fits : Fits s) :
    Replay s.pc (retPC s) s (beforeCopyTrace s) (copyEntryState s) ∧ Cursor s 22 (copyArgs s) := by
  obtain ⟨capacity, ready⟩ := enough_capacity entry fits
  obtain ⟨payload, arguments⟩ := output_arguments entry fits ready
  exact ⟨(capacity.append payload).append (call_copy entry arguments), arguments⟩

theorem clear_status {s u : State} (entry : Entry s) (cursor : Cursor s 23 u) :
    Replay s.pc (retPC s) u [event s.pc 23] (writeNext u .x0 0) ∧ Cursor s 24 (writeNext u .x0 0) := by
  apply cursor.register entry rfl .x0 0 none rfl
  rfl

theorem capacity_trace_bound (s : State) : (capacityTrace s).length ≤ 16 := by
  unfold capacityTrace compareTrace
  rw [List.length_append]
  have fixed : (entryTrace s).length = 14 := rfl
  rw [fixed]
  split
  · exact (by decide : 14 + 0 ≤ 16)
  · exact (by decide : 14 + 2 ≤ 16)

theorem successful_run {s : State} (copy : CheckedCopy) (entry : Entry s) (fits : Fits s) :
    ∃ t, Completed s t (successTrace s (copyTrace s)) ∧
      (successTrace s (copyTrace s)).length ≤ 1535 ∧ Result s t ∧ Frame s t.mem ∧
      t.status = .Running ∧ t.pc = retPC s ∧ t.sp = s.sp ∧ Nonvolatile s t ∧
        t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab := by
  obtain ⟨before, args⟩ := go_to_copy entry fits
  obtain ⟨u, events, copied, pc, running, sp, control, symbols, memory, frame, shape, length⟩ :=
    copy_outcome copy entry args fits
  subst events
  obtain ⟨clear, ready⟩ := clear_status entry ⟨running, pc, frame⟩
  have outMem : (writeNext u .x0 0).mem = recordMemory s (spilled s) :=
    memory.trans (staged_record s)
  have saved : StackPreserved s (writeNext u .x0 0).mem := outMem.symm ▸ recorded_stack entry fits
  have restore : AfterCursor s 24 (writeNext u .x0 0) :=
    ⟨ready.pc, ready.ready, return_frame entry ready.frame saved, sp⟩
  obtain ⟨t, finished, returned, unwind, live, mem, result, kept, ctrl, sym⟩ := finish entry restore
  refine ⟨t, .copied before rfl rfl copied (clear.append finished) returned,
    ?_, success_result entry fits result (mem.trans outMem), mem.symm ▸ ready.frame,
    live, returned, unwind, kept, ctrl.trans control, sym.trans symbols⟩
  have cap := capacity_trace_bound s
  have count : originSize s ≤ 300 := entry.countFits
  unfold successTrace Transcript.length Transcript.body beforeCopyTrace
  simp only [List.length_append]
  change (capacityTrace s).length + 6 + 1 + 8 + (copyTrace s).length ≤ 1535
  omega

theorem unsuccessful_run {s : State} (entry : Entry s) (fits : ¬Fits s) :
    ∃ t, Completed s t (shortTrace s) ∧ (shortTrace s).length ≤ 1535 ∧ Result s t ∧ Frame s t.mem ∧
      t.status = .Running ∧ t.pc = retPC s ∧ t.sp = s.sp ∧ Nonvolatile s t ∧
        t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab := by
  obtain ⟨before, ready⟩ := short_capacity entry fits
  obtain ⟨memory, sp, code, control, symbols⟩ := short_state s
  have saved : StackPreserved s (shortReturn s).mem := by
    rw [memory]
    exact fun _ _ => rfl
  have restore : AfterCursor s 24 (shortReturn s) :=
    ⟨ready.pc, ready.ready, return_frame entry ready.frame saved, sp⟩
  obtain ⟨t, finished, returned, unwind, live, mem, result, kept, ctrl, sym⟩ := finish entry restore
  refine ⟨t, .short (before.append finished) returned, ?_,
    short_result entry fits (result.trans code) (mem.trans memory), mem.symm ▸ ready.frame,
    live, returned, unwind, kept, ctrl.trans control, sym.trans symbols⟩
  have cap := capacity_trace_bound s
  unfold shortTrace Transcript.length Transcript.body
  simp only [List.append_nil, List.length_append]
  change (capacityTrace s).length + 7 + 0 ≤ 1535
  omega

end Discv5.LocalRecord.ARM64
