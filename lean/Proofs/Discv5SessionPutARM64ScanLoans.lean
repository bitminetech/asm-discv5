import Proofs.Discv5SessionPutARM64SetupTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def ScanLoan (base table : Address) (e : Access) : Prop :=
  (∃ i : Site, e.pc = sitePC base i) ∧ e.write = none ∧
    (e.read = none ∨ ∃ j < 256, e.read = some (scanSlot table j+64#64,8))

theorem free_events_loans (base table : Address) (index : Nat) (hi : index < 256) :
    ∀ e ∈ freeEvents base table index, ScanLoan base table e := by
  intro e h
  simp only [freeEvents,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨⟨26,rfl⟩,rfl,Or.inr ⟨index,hi,rfl⟩⟩
  · exact ⟨⟨27,rfl⟩,rfl,Or.inl rfl⟩

theorem occupied_events_loans (base table : Address) (index oldest : Nat)
    (hi : index < 256) (ho : oldest < 256) :
    ∀ e ∈ occupiedEvents base table index oldest, ScanLoan base table e := by
  intro e h
  simp only [occupiedEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | rfl | rfl | rfl | rfl | rfl | rfl
  · exact free_events_loans base table index hi e h
  · exact ⟨⟨28,rfl⟩,rfl,Or.inr ⟨oldest,ho,rfl⟩⟩
  · exact ⟨⟨29,rfl⟩,rfl,Or.inl rfl⟩
  · exact ⟨⟨30,rfl⟩,rfl,Or.inl rfl⟩
  · exact ⟨⟨31,rfl⟩,rfl,Or.inl rfl⟩
  · exact ⟨⟨32,rfl⟩,rfl,Or.inl rfl⟩
  · exact ⟨⟨33,rfl⟩,rfl,Or.inl rfl⟩

theorem scan_events_loans (n : Nat) : ∀ (base table : Address)
    (slots : Nat → Discv5.SessionFind.Slot) (index oldest : Nat),
    index+n < 256 → oldest < 256 →
    ∀ e ∈ scanEvents base table slots n index oldest, ScanLoan base table e := by
  induction n with
  | zero =>
    intro base table slots index oldest hi ho e h
    simp only [scanEvents] at h
    split at h
    · exact free_events_loans base table index (by omega) e h
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | rfl
      · exact occupied_events_loans base table index oldest (by omega) ho e h
      · exact ⟨⟨34,rfl⟩,rfl,Or.inl rfl⟩
  | succ n ih =>
    intro base table slots index oldest hi ho e h
    simp only [scanEvents] at h
    split at h
    · exact free_events_loans base table index (by omega) e h
    · simp only [List.mem_append] at h
      rcases h with h | h
      · exact occupied_events_loans base table index oldest (by omega) ho e h
      · apply ih base table slots (index+1) _ (by omega) (by split <;> omega) e h

theorem setup_events_loans (base table : Address) (n : Nat) : ∀ start,
    start+n ≤ 7 → ∀ e ∈ setupEvents base start n, ScanLoan base table e := by
  induction n with
  | zero => simp [setupEvents]
  | succ n ih =>
    intro start h e he
    simp only [setupEvents,List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨⟨⟨19+start,by omega⟩,rfl⟩,rfl,Or.inl rfl⟩
    · exact ih (start+1) (by omega) e he

def SelectLoan (base table scratch : Address) (e : Access) : Prop :=
  (∃ i : Site, e.pc = sitePC base i) ∧ e.write = none ∧
    (e.read = none ∨ e.read = some (scratch,8) ∨
      ∃ j < 256, e.read = some (scanSlot table j+64#64,8))

theorem select_after_find_trace_loans {base stop : Address} {s : State}
    {slots : Nat → Discv5.SessionFind.Slot} (ready : SelectReady base stop s slots) :
    ∃ trace t, Replay base stop s trace t ∧
      trace = [⟨sitePC base (16 : Site),none,none⟩,⟨sitePC base (17 : Site),none,none⟩] ++
        (if s.readReg64 .x0 = 0#64 then
          [⟨sitePC base (18 : Site),some (s.readReg64 (.gpr 28)+8#64,8),none⟩] ++
          setupEvents base 0 7 ++ scanEvents base
            (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64) slots 255 0 0 else []) ∧
      (∀ e ∈ trace, SelectLoan base
        (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64)
        (s.readReg64 (.gpr 28)+8#64) e) ∧
      (∀ e ∈ trace, ∀ addr width, e.read = some (addr,width) → s.mem.canRead addr width = true) ∧
      t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = (if s.readReg64 .x0 = 0#64 then
        scanSlot (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64)
          (chooseFreeOrOldest slots 256 0 0) else s.readReg64 .x0) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  obtain ⟨trace,t,run,eq,pc,slot,mem,status,sp,kept⟩ :=
    select_after_find_trace slots ready.loaded ready.running ready.pc ready.stops
      ready.scratchRead ready.readable ready.values
  have loan : ∀ e ∈ trace, SelectLoan base
      (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64)
      (s.readReg64 (.gpr 28)+8#64) e := by
    intro e he
    rw [eq] at he
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with (rfl | rfl) | he
    · exact ⟨⟨16,rfl⟩,rfl,Or.inl rfl⟩
    · exact ⟨⟨17,rfl⟩,rfl,Or.inl rfl⟩
    · split at he
      · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with (rfl | he) | he
        · exact ⟨⟨18,rfl⟩,rfl,Or.inr (Or.inl rfl)⟩
        · have h := setup_events_loans base (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64) 7 0 (by decide) e he
          exact ⟨h.1,h.2.1,h.2.2.imp_right Or.inr⟩
        · have h := scan_events_loans 255 base _ slots 0 0 (by decide) (by decide) e he
          exact ⟨h.1,h.2.1,h.2.2.imp_right Or.inr⟩
      · simp at he
  refine ⟨trace,t,run,eq,loan,?_,pc,slot,mem,status,sp,kept⟩
  intro e he addr width read
  by_cases missing : s.readReg64 .x0 = 0#64
  · rcases (loan e he).2.2 with no | scratch | ⟨j,hj,marker⟩
    · rw [read] at no; contradiction
    · rw [read] at scratch; cases scratch; exact ready.scratchRead missing
    · rw [read] at marker; cases marker; exact ready.readable missing j hj
  · rw [eq] at he
    simp only [if_neg missing,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> contradiction

end Discv5.SessionPut.ARM64
