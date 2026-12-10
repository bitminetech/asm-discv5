import Proofs.Discv5SetEndpointARM64IPCall
import Equal.Discv5EntrySetARM64

namespace Discv5.SetEndpoint.ARM64

open Arm64 Discv5.Baseline

/-- A table update only consults old bytes inside the valid slot range when
observed at a valid slot. -/
theorem outputByte_agrees (outcome : Discv5.EntrySet.Outcome)
    (entry : Discv5.EntrySet.Entry) (left right : Nat → Nat → UInt8) (count slot off : Nat)
    (slotFit : slot < Discv5.EntrySet.capacity) (offFit : off < Discv5.EntrySet.slotSize)
    (same : ∀ i < Discv5.EntrySet.capacity, ∀ j < Discv5.EntrySet.slotSize, left i j = right i j) :
    Discv5.EntrySet.outputByte outcome entry left count slot off =
      Discv5.EntrySet.outputByte outcome entry right count slot off := by
  cases outcome with
  | full => exact same slot slotFit off offFit
  | replaced i =>
    by_cases h : slot = i
    · subst i
      simp [Discv5.EntrySet.outputByte, Discv5.EntrySet.overwriteByte, same slot slotFit off offFit]
    · simp [Discv5.EntrySet.outputByte, h, same slot slotFit off offFit]
  | inserted i =>
    by_cases h : slot = i
    · subst i
      simp [Discv5.EntrySet.outputByte, Discv5.EntrySet.overwriteByte, same slot slotFit off offFit]
    · by_cases shift : i < slot ∧ slot ≤ count
      · have fit : slot - 1 < Discv5.EntrySet.capacity := by omega
        simp [Discv5.EntrySet.outputByte, h, shift, same (slot-1) fit off offFit]
      · simp [Discv5.EntrySet.outputByte, h, shift, same slot slotFit off offFit]

/-- At the actual IPv4 or IPv6 address-entry call site, every slot byte
follows the verified native entry_set postcondition. The caller-side relation
that translates these child coordinates to the initial table is separate. -/
theorem address_call_raw {s : State} (entry : Entry s) (v6 : Bool)
    (known : family s = if v6 then 6#64 else 4#64)
    (ready : Cursor s (dispatchSite s) (dispatchState s)) :
    ∃ (t : State) (child : List Discv5.EntrySet.ARM64.Event),
      Replay s.pc (continuation s) (dispatchState s)
        (ipPrefixEvents s v6 ++ child.map Event.entrySet) t ∧
      Discv5.EntrySet.ARM64.Completed (ipLinked s v6) t child ∧
      let u := ipLinked s v6
      let (outcome, _) := Discv5.EntrySet.update (Discv5.EntrySet.ARM64.oldEntries u)
        (Discv5.EntrySet.ARM64.input u)
      ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
        Discv5.EntrySet.ARM64.oldByte u t.mem slot off =
          Discv5.EntrySet.outputByte outcome (Discv5.EntrySet.ARM64.input u)
            (Discv5.EntrySet.ARM64.oldByte u u.mem) (Discv5.EntrySet.ARM64.count u) slot off := by
  let u := ipLinked s v6
  have start := ip_subcall entry v6 known ready
  have childEntry := ip_entry entry v6
  obtain ⟨t, events, call, done, result, _, _, _, _⟩ :=
    call_table_with_reads (initial:=s) (s:=u) _root_.ARM64.discv5_entry_set.equal
      (ip_site_is_call v6) rfl rfl childEntry
  exact ⟨t, events, start.append call, done, result.2.2.2.1⟩

/-- The first call's byte update, expressed in the original caller's table
coordinates and initial byte contents. -/
theorem address_call_initial_bytes {s : State} (entry : Entry s) (v6 : Bool)
    (known : family s = if v6 then 6#64 else 4#64)
    (ready : Cursor s (dispatchSite s) (dispatchState s)) :
    ∃ (t : State) (child : List Discv5.EntrySet.ARM64.Event),
      Replay s.pc (continuation s) (dispatchState s)
        (ipPrefixEvents s v6 ++ child.map Event.entrySet) t ∧
      Discv5.EntrySet.ARM64.Completed (ipLinked s v6) t child ∧
      ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
        Discv5.EntrySet.ARM64.oldByte s t.mem slot off =
          Discv5.EntrySet.outputByte (afterAddress s v6).1 (addressRow s v6)
            (Discv5.EntrySet.ARM64.oldByte s s.mem) (Discv5.EntrySet.ARM64.count s) slot off := by
  obtain ⟨t, child, run, done, bytes⟩ := address_call_raw entry v6 known ready
  let u := ipLinked s v6
  have ptr : u.readReg64 .x0 = s.readReg64 .x0 := (ip_registers s v6).1
  have saved : StackFrame s u.mem := spilled_frame entry 6 (by decide)
  have rows := stack_old_entries entry saved ptr
  have input : Discv5.EntrySet.ARM64.input u = addressRow s v6 := address_row entry v6
  have same (i : Nat) (fit : i < Discv5.EntrySet.capacity) (j : Nat)
      (inside : j < Discv5.EntrySet.slotSize) :
      Discv5.EntrySet.ARM64.oldByte u u.mem i j = Discv5.EntrySet.ARM64.oldByte s s.mem i j := by
    have base : Discv5.EntrySet.ARM64.oldByte u u.mem i j = Discv5.EntrySet.ARM64.oldByte s u.mem i j := by
      simp only [Discv5.EntrySet.ARM64.oldByte, Discv5.EntrySet.ARM64.slotAddress,
        Discv5.EntrySet.ARM64.tableAddress, Discv5.EntrySet.ARM64.stateAddress, ptr]
    exact base.trans (stack_byte_eq saved entry fit inside)
  refine ⟨t, child, run, done, ?_⟩
  intro slot fit off inside
  have result := bytes slot fit off inside
  have outputBase : Discv5.EntrySet.ARM64.oldByte u t.mem slot off =
      Discv5.EntrySet.ARM64.oldByte s t.mem slot off := by
    simp only [Discv5.EntrySet.ARM64.oldByte, Discv5.EntrySet.ARM64.slotAddress,
      Discv5.EntrySet.ARM64.tableAddress, Discv5.EntrySet.ARM64.stateAddress, ptr]
  rw [outputBase, rows.2, input, rows.1] at result
  change Discv5.EntrySet.ARM64.oldByte s t.mem slot off =
    Discv5.EntrySet.outputByte (afterAddress s v6).1 (addressRow s v6)
      (Discv5.EntrySet.ARM64.oldByte u u.mem) (Discv5.EntrySet.ARM64.count s) slot off at result
  exact result.trans (outputByte_agrees _ _ _ _ _ _ _ fit inside same)

theorem ip_done_bytes {s t : State} (entry : Entry s) {v6 : Bool}
    (known : family s = if v6 then 6#64 else 4#64) (ip : IPDone s t v6) :
    ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.ARM64.oldByte s t.mem slot off =
        Discv5.EntrySet.outputByte (afterAddress s v6).1 (addressRow s v6)
          (Discv5.EntrySet.ARM64.oldByte s s.mem) (Discv5.EntrySet.ARM64.count s) slot off := by
  obtain ⟨_, configured⟩ := configure entry
  obtain ⟨_, dispatched⟩ := dispatch entry configured
  obtain ⟨u, _, _, complete, bytes⟩ := address_call_initial_bytes entry v6 known dispatched
  obtain ⟨_, other⟩ := ip.childComplete
  have equal := (Discv5.EntrySet.ARM64.completed_unique (ip_entry entry v6) other complete).1
  rw [equal]
  exact bytes

end Discv5.SetEndpoint.ARM64
